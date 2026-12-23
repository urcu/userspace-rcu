// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Userspace RCU library - test the signal mask of the library threads
 */

#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdlib.h>

#include <urcu.h>
#include <urcu/call-rcu.h>
#include <urcu/compiler.h>
#include <urcu/defer.h>
#include <urcu/rculfhash.h>
#include <urcu/uatomic.h>

#include "tap.h"

/* Synchronous signals, which the library threads must not block. */
static const int sync_signals[] = {
	SIGBUS, SIGFPE, SIGILL, SIGSEGV, SIGSYS, SIGTRAP,
};

static pthread_t main_thread;
/* 0: no callback ran. 1: expected signal mask. -1: other signal mask. */
static int result;

static void check_mask(void)
{
	sigset_t mask;
	size_t i;
	int ret = 1;

	if (pthread_sigmask(SIG_BLOCK, NULL, &mask))
		abort();
	for (i = 0; i < CAA_ARRAY_SIZE(sync_signals); i++) {
		if (sigismember(&mask, sync_signals[i]))
			ret = -1;
	}
	if (!sigismember(&mask, SIGUSR1) || !sigismember(&mask, SIGTERM))
		ret = -1;
	uatomic_store(&result, ret);
}

static void call_rcu_callback(struct rcu_head *head __attribute__((__unused__)))
{
	check_mask();
}

static void defer_callback(void *p __attribute__((__unused__)))
{
	/*
	 * Only check the defer thread. The main thread also runs callbacks:
	 * rcu_defer_unregister_thread() runs the ones which are still queued.
	 */
	if (!pthread_equal(pthread_self(), main_thread))
		check_mask();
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

/*
 * Check the signal mask when the hash table worker thread frees memory.
 * cds_lfht_destroy() leaves the free of a CDS_LFHT_AUTO_RESIZE table to this
 * thread.
 */
static void test_free(void *state __attribute__((__unused__)), void *ptr)
{
	if (!pthread_equal(pthread_self(), main_thread))
		check_mask();
	free(ptr);
}

static const struct cds_lfht_alloc alloc = {
	.malloc = test_malloc,
	.calloc = test_calloc,
	.realloc = test_realloc,
	.aligned_alloc = test_aligned_alloc,
	.free = test_free,
};

/*
 * Wait up to about 10s for a library thread to check its signal mask, then
 * reset the result. Return 1 if the mask was the expected one, 0 otherwise.
 */
static int wait_result(void)
{
	int i, ret = 0;

	for (i = 0; i < 10000 && !ret; i++) {
		(void) poll(NULL, 0, 1);
		ret = uatomic_load(&result);
	}
	uatomic_store(&result, 0);
	return ret == 1;
}

int main(void)
{
	struct rcu_head head;
	struct cds_lfht *ht;

	plan_tests(3);

	main_thread = pthread_self();
	rcu_register_thread();

	call_rcu(&head, call_rcu_callback);
	ok(wait_result(), "Signal mask of the call_rcu thread");
	rcu_barrier();

	if (rcu_defer_register_thread())
		abort();
	defer_rcu(defer_callback, NULL);
	ok(wait_result(), "Signal mask of the defer_rcu thread");
	rcu_defer_unregister_thread();

	ht = cds_lfht_new_with_flavor_alloc(1, 1, 0, CDS_LFHT_AUTO_RESIZE,
			&rcu_flavor, &alloc, NULL);
	if (!ht || cds_lfht_destroy(ht, NULL))
		abort();
	ok(wait_result(), "Signal mask of the hash table worker thread");

	rcu_unregister_thread();

	return exit_status();
}
