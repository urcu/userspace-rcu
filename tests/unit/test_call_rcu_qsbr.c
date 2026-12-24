// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Userspace RCU library - test that an online QSBR thread can wait for a
 * call_rcu thread which waits for a grace period
 */

#include <poll.h>
#include <stdlib.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include <urcu/urcu-qsbr.h>

#include "tap.h"

#define WAIT_MS		300
#define TIMEOUT_S	10
#define EXIT_SKIP	77

static struct rcu_head head, slow_head;

/*
 * Queue the callback again, so that the call_rcu thread always has a grace
 * period to wait for.
 */
static void callback(struct rcu_head *rcu_head)
{
	urcu_qsbr_call_rcu(rcu_head, callback);
}

static void slow_callback(struct rcu_head *rcu_head __attribute__((__unused__)))
{
	(void) poll(NULL, 0, WAIT_MS);
}

/* Queue the callback in the call_rcu thread of @crdp. */
static void queue_callback(struct call_rcu_data *crdp, struct rcu_head *rcu_head,
		void (*func)(struct rcu_head *rcu_head))
{
	urcu_qsbr_set_thread_call_rcu_data(crdp);
	urcu_qsbr_call_rcu(rcu_head, func);
	urcu_qsbr_set_thread_call_rcu_data(NULL);
	/* Let the call_rcu thread start to wait for a grace period. */
	(void) poll(NULL, 0, WAIT_MS);
}

static struct call_rcu_data *create_worker(void)
{
	struct call_rcu_data *crdp = urcu_qsbr_create_call_rcu_data(0, -1);

	if (!crdp)
		abort();
	return crdp;
}

static void test_data_free(void)
{
	struct call_rcu_data *crdp = create_worker();

	queue_callback(crdp, &head, callback);
	urcu_qsbr_call_rcu_data_free(crdp);
}

/*
 * urcu_qsbr_free_all_cpu_call_rcu_data() first waits for the call_rcu thread of
 * CPU 0, which runs the slow callback. This gives time to the call_rcu thread of
 * CPU 1 to start to wait for its next grace period.
 */
static void test_free_all_cpu(void)
{
	struct call_rcu_data *slow_crdp = create_worker(), *crdp = create_worker();

	if (urcu_qsbr_set_cpu_call_rcu_data(0, slow_crdp) ||
			urcu_qsbr_set_cpu_call_rcu_data(1, crdp)) {
		_exit(EXIT_SKIP);
	}
	queue_callback(slow_crdp, &slow_head, slow_callback);
	queue_callback(crdp, &head, callback);
	urcu_qsbr_free_all_cpu_call_rcu_data();
}

static void test_before_fork(void)
{
	queue_callback(urcu_qsbr_get_default_call_rcu_data(), &head, callback);
	urcu_qsbr_call_rcu_before_fork();
	urcu_qsbr_call_rcu_after_fork_parent();
}

/*
 * Run the test in a child process. SIGALRM kills the child if it hangs. Return
 * the exit status of the child, or -1 on error.
 */
static int run_test(void (*test)(void))
{
	int status = -1;
	pid_t pid;

	pid = fork();
	if (!pid) {
		alarm(TIMEOUT_S);
		urcu_qsbr_register_thread();
		test();
		_exit(!urcu_qsbr_read_ongoing());
	}
	if (pid < 0 || waitpid(pid, &status, 0) != pid || !WIFEXITED(status))
		return -1;
	return WEXITSTATUS(status);
}

int main(void)
{
	int ret;

	plan_tests(3);

	ok(!run_test(test_data_free),
		"urcu_qsbr_call_rcu_data_free() returns, and the thread is still online");
	ret = run_test(test_free_all_cpu);
	if (ret == EXIT_SKIP)
		skip(1, "This test needs per-CPU call_rcu threads and two CPUs");
	else
		ok(!ret, "urcu_qsbr_free_all_cpu_call_rcu_data() returns, and the thread is still online");
	ok(!run_test(test_before_fork),
		"urcu_qsbr_call_rcu_before_fork() returns, and the thread is still online");

	return exit_status();
}
