// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Userspace RCU library - test the registration of defer_rcu() threads and
 * rcu_defer_barrier()
 */

#include <poll.h>
#include <pthread.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include <urcu.h>
#include <urcu/defer.h>
#include <urcu/uatomic.h>

#include "tap.h"

#define NR_REGISTER	2
#define TIMEOUT_MS	10000
#define READER_MS	400

static int nr_called;
static int reader_ready, reader_release, callback_queued;

static void callback(void *p __attribute__((__unused__)))
{
	uatomic_inc(&nr_called);
}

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

/*
 * Wait until the defer thread has run @nr callbacks. Return 0 if it did not
 * within TIMEOUT_MS.
 */
static int wait_callbacks(int nr)
{
	int i;

	for (i = 0; i < TIMEOUT_MS; i++) {
		if (uatomic_load(&nr_called) == nr)
			return 1;
		(void) poll(NULL, 0, 1);
	}
	return 0;
}

/*
 * Stay in a read-side critical section until READER_MS after reader_release is
 * set. The unregistration waits for it before it runs the callback.
 */
static void *reader_thread(void *arg)
{
	rcu_register_thread();
	rcu_read_lock();
	set_flag(&reader_ready);
	wait_flag(&reader_release);
	(void) poll(NULL, 0, READER_MS);
	rcu_read_unlock();
	rcu_unregister_thread();
	return arg;
}

/* Queue a callback, which the unregistration runs after a grace period. */
static void *unregister_thread(void *arg)
{
	if (rcu_defer_register_thread())
		abort();
	defer_rcu(callback, NULL);
	set_flag(&callback_queued);
	rcu_defer_unregister_thread();
	return arg;
}

/*
 * Check that rcu_defer_barrier() waits for a callback which was queued before
 * the call, when the only registered thread is unregistering.
 */
static void test_barrier_unregister(void)
{
	pthread_t reader, unregister;
	int nr = uatomic_load(&nr_called);

	if (pthread_create(&reader, NULL, reader_thread, NULL))
		abort();
	wait_flag(&reader_ready);
	if (pthread_create(&unregister, NULL, unregister_thread, NULL))
		abort();
	wait_flag(&callback_queued);
	set_flag(&reader_release);
	/* Let the thread start its unregistration. */
	(void) poll(NULL, 0, READER_MS / 4);
	rcu_defer_barrier();
	ok(uatomic_load(&nr_called) == nr + 1,
		"rcu_defer_barrier() waits for the callback of an unregistering thread");
	if (pthread_join(unregister, NULL) || pthread_join(reader, NULL))
		abort();
}

/*
 * Stop the defer thread in a process which cannot open files. Use a child
 * process, so that the limit and an abort do not affect the other tests.
 */
static void test_stop_without_fd(void)
{
	struct rlimit limit = { 0, 0 };
	int status = -1;
	pid_t pid;

	pid = fork();
	if (!pid) {
		if (rcu_defer_register_thread() ||
				setrlimit(RLIMIT_NOFILE, &limit))
			_exit(1);
		rcu_defer_unregister_thread();
		_exit(0);
	}
	ok(pid > 0 && waitpid(pid, &status, 0) == pid &&
		WIFEXITED(status) && !WEXITSTATUS(status),
		"The defer thread stops without a free file descriptor");
}

int main(void)
{
	int i;

	plan_tests(2 * NR_REGISTER + 2);

	/*
	 * Keep this test first. If this process loads libgcc_s.so.1 before
	 * the fork, the child inherits it. The test then passes even if the
	 * defer thread needs this library to exit.
	 */
	test_stop_without_fd();

	rcu_register_thread();
	for (i = 1; i <= NR_REGISTER; i++) {
		ok(!rcu_defer_register_thread(), "Register thread, pass %d", i);
		defer_rcu(callback, NULL);
		/*
		 * Wait for the defer thread to run the callback. Otherwise
		 * the unregistration would run it.
		 */
		ok(wait_callbacks(i), "Defer thread runs the callback, pass %d", i);
		rcu_defer_unregister_thread();
	}
	rcu_unregister_thread();

	test_barrier_unregister();

	return exit_status();
}
