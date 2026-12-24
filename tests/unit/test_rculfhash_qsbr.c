// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Userspace RCU library - test that a QSBR thread which waits for the resize
 * mutex of a hash table does not delay a grace period
 */

#include <poll.h>
#include <pthread.h>
#include <stdlib.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include <urcu/uatomic.h>
#include <urcu/urcu-qsbr.h>
#include <urcu/rculfhash.h>

#include "tap.h"

#define NR_BUCKETS	64
#define NR_NODES	16
#define WAIT_MS		300
#define TIMEOUT_S	10

static pthread_t main_thread;
static int worker_blocked, worker_release;

/*
 * Flags between threads. Do not use POSIX unnamed semaphores: sem_init()
 * always fails on macOS.
 */
static void set_flag(int *flag)
{
	uatomic_store(flag, 1, CMM_RELEASE);
}

static void wait_flag(int *flag)
{
	while (!uatomic_load(flag, CMM_ACQUIRE))
		(void) poll(NULL, 0, 1);
}

static void *test_malloc(void *state __attribute__((__unused__)), size_t size)
{
	return malloc(size);
}

static void *test_calloc(void *state __attribute__((__unused__)), size_t nmemb,
		size_t size)
{
	return calloc(nmemb, size);
}

static void *test_realloc(void *state __attribute__((__unused__)), void *ptr,
		size_t size)
{
	return realloc(ptr, size);
}

static void *test_aligned_alloc(void *state __attribute__((__unused__)),
		size_t alignment, size_t size)
{
	void *ptr;

	if (posix_memalign(&ptr, alignment, size))
		return NULL;
	return ptr;
}

/* Block the worker thread of the hash tables the first time it frees memory. */
static void test_free(void *state __attribute__((__unused__)), void *ptr)
{
	static int blocked;

	if (!pthread_equal(pthread_self(), main_thread) && !blocked) {
		blocked = 1;
		set_flag(&worker_blocked);
		wait_flag(&worker_release);
	}
	free(ptr);
}

static const struct cds_lfht_alloc blocking_alloc = {
	.malloc = test_malloc,
	.calloc = test_calloc,
	.realloc = test_realloc,
	.aligned_alloc = test_aligned_alloc,
	.free = test_free,
};

/*
 * Shrink the table. This holds the resize mutex and waits for grace periods,
 * which the main thread delays while it is online.
 */
static void *shrink_thread(void *arg)
{
	urcu_qsbr_register_thread();
	cds_lfht_resize(arg, 1);
	urcu_qsbr_unregister_thread();
	return NULL;
}

static void start_shrink(pthread_t *thread, struct cds_lfht *ht)
{
	if (pthread_create(thread, NULL, shrink_thread, ht))
		abort();
	/* Let the thread start to wait for a grace period. */
	(void) poll(NULL, 0, WAIT_MS);
}

/* The main thread is online, and waits for the mutex in cds_lfht_resize(). */
static void test_application_thread(void)
{
	struct cds_lfht *ht;
	pthread_t thread;

	ht = cds_lfht_new_flavor(NR_BUCKETS, 1, 0, 0, &urcu_qsbr_flavor, NULL);
	if (!ht)
		abort();
	start_shrink(&thread, ht);
	cds_lfht_resize(ht, 1);
	if (!urcu_qsbr_read_ongoing())
		abort();
	urcu_qsbr_thread_offline();
	if (pthread_join(thread, NULL))
		abort();
}

/* The worker thread waits for the mutex to run an automatic resize. */
static void test_worker_thread(void)
{
	static struct cds_lfht_node nodes[NR_NODES];
	struct cds_lfht *ht, *blocking_ht;
	pthread_t thread;
	int i;

	ht = cds_lfht_new_flavor(NR_BUCKETS, 1, 0, CDS_LFHT_AUTO_RESIZE,
			&urcu_qsbr_flavor, NULL);
	blocking_ht = cds_lfht_new_with_flavor_alloc(1, 1, 0,
			CDS_LFHT_AUTO_RESIZE, &urcu_qsbr_flavor,
			&blocking_alloc, NULL);
	if (!ht || !blocking_ht)
		abort();
	/* The worker thread blocks when it destroys this table. */
	if (cds_lfht_destroy(blocking_ht, NULL))
		abort();
	wait_flag(&worker_blocked);
	/*
	 * A long chain in one bucket queues a resize for the worker thread. The
	 * chain length only counts different hash values.
	 */
	for (i = 0; i < NR_NODES; i++) {
		cds_lfht_node_init(&nodes[i]);
		cds_lfht_add(ht, i * NR_BUCKETS, &nodes[i]);
	}
	start_shrink(&thread, ht);
	set_flag(&worker_release);
	/* Let the worker thread start to wait for the mutex. */
	(void) poll(NULL, 0, WAIT_MS);
	urcu_qsbr_thread_offline();
	if (pthread_join(thread, NULL))
		abort();
}

/* Run the test in a child process. SIGALRM kills the child if it hangs. */
static int run_test(void (*test)(void))
{
	int status = -1;
	pid_t pid;

	pid = fork();
	if (!pid) {
		alarm(TIMEOUT_S);
		main_thread = pthread_self();
		urcu_qsbr_register_thread();
		test();
		_exit(0);
	}
	return pid > 0 && waitpid(pid, &status, 0) == pid &&
		WIFEXITED(status) && !WEXITSTATUS(status);
}

int main(void)
{
	plan_tests(2);

	ok(run_test(test_application_thread),
		"cds_lfht_resize() waits for a concurrent resize");
	ok(run_test(test_worker_thread),
		"The worker thread waits for a concurrent resize");

	return exit_status();
}
