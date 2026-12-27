// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Userspace RCU library - test calls which wait for a grace period, from
 * outside and from inside a read-side critical section.
 *
 * Test synchronize_rcu(), rcu_barrier(), defer_rcu() and the liburcu-defer
 * calls which take its mutexes. Outside of a read-side critical section,
 * each call must return. Inside one, each call must abort, even with no
 * callback queued. The abort needs a library built with the debug checks, so
 * the inside cases are skipped without them.
 *
 * Each call runs in its own child process, so that an abort or a hang does
 * not stop the test.
 *
 * Build with one of TEST_FLAVOR_MB, TEST_FLAVOR_MEMB or TEST_FLAVOR_BP.
 */

#include <poll.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/resource.h>
#include <sys/types.h>
#include <sys/wait.h>

#if defined(TEST_FLAVOR_MB)
# define RCU_MB
# include <urcu.h>
# define FLAVOR_NAME	"mb"
#elif defined(TEST_FLAVOR_MEMB)
# define RCU_MEMBARRIER
# include <urcu.h>
# define FLAVOR_NAME	"memb"
#elif defined(TEST_FLAVOR_BP)
# include <urcu-bp.h>
# define FLAVOR_NAME	"bp"
#else
# error "Define TEST_FLAVOR_MB, TEST_FLAVOR_MEMB or TEST_FLAVOR_BP."
#endif
#include <urcu-call-rcu.h>
#include <urcu-defer.h>
#include <urcu/assert.h>

#include "tap.h"

#define NR_TESTS	(2 * NR_WAIT_KINDS)

/* Bound each child: without the check, synchronize_rcu() never returns. */
#define CHILD_TIMEOUT_S	10

/*
 * The library aborts only when both of these hold. The test is built
 * with the same flags as the library.
 */
#if (defined(DEBUG_RCU) || defined(CONFIG_RCU_DEBUG)) && !defined(NDEBUG)
# define LIB_DEBUG_CHECKS	1
#else
# define LIB_DEBUG_CHECKS	0
#endif

/* WAIT_DEFER_RCU and the kinds after it use liburcu-defer. */
enum wait_kind {
	WAIT_SYNCHRONIZE_RCU,
	WAIT_RCU_BARRIER,
	WAIT_DEFER_RCU,
	WAIT_DEFER_BARRIER,
	WAIT_DEFER_BARRIER_THREAD,
	WAIT_DEFER_UNREGISTER,
	WAIT_DEFER_REGISTER,
	NR_WAIT_KINDS,
};

static const char *wait_name[] = {
	[WAIT_SYNCHRONIZE_RCU] = "synchronize_rcu()",
	[WAIT_RCU_BARRIER] = "rcu_barrier()",
	[WAIT_DEFER_RCU] = "defer_rcu()",
	[WAIT_DEFER_BARRIER] = "rcu_defer_barrier()",
	[WAIT_DEFER_BARRIER_THREAD] = "rcu_defer_barrier_thread()",
	[WAIT_DEFER_UNREGISTER] = "rcu_defer_unregister_thread()",
	[WAIT_DEFER_REGISTER] = "rcu_defer_register_thread()",
};

static void noop_cb(void *p __attribute__((unused)))
{
}

static void do_wait(enum wait_kind kind)
{
	switch (kind) {
	case WAIT_SYNCHRONIZE_RCU:
		synchronize_rcu();
		break;
	case WAIT_RCU_BARRIER:
		rcu_barrier();
		break;
	case WAIT_DEFER_RCU:
		defer_rcu(noop_cb, NULL);
		break;
	case WAIT_DEFER_BARRIER:
		rcu_defer_barrier();
		break;
	case WAIT_DEFER_BARRIER_THREAD:
		rcu_defer_barrier_thread();
		break;
	case WAIT_DEFER_UNREGISTER:
		rcu_defer_unregister_thread();
		break;
	case WAIT_DEFER_REGISTER:
		if (rcu_defer_register_thread())
			_exit(2);
		break;
	case NR_WAIT_KINDS:
		break;
	}
}

static void child(enum wait_kind kind, int in_read_side)
{
	struct rlimit no_core = { 0, 0 };

	/* The expected abort must not write a core file. */
	(void) setrlimit(RLIMIT_CORE, &no_core);
	alarm(CHILD_TIMEOUT_S);

	rcu_register_thread();
	if (kind >= WAIT_DEFER_RCU && kind != WAIT_DEFER_REGISTER
			&& rcu_defer_register_thread())
		_exit(2);
	if (in_read_side)
		rcu_read_lock();
	do_wait(kind);
	if (in_read_side)
		rcu_read_unlock();
	if (kind >= WAIT_DEFER_RCU && kind != WAIT_DEFER_UNREGISTER) {
		rcu_defer_barrier();
		rcu_defer_unregister_thread();
	}
	rcu_unregister_thread();
	_exit(0);
}

/*
 * Return the child's wait status, or -1 if fork() or waitpid() fails.
 *
 * The bp synchronize_rcu() blocks all signals while it waits, SIGALRM
 * included. So the parent kills a child which outlives its alarm.
 */
static int run_child(enum wait_kind kind, int in_read_side)
{
	unsigned int waited_ms = 0;
	pid_t pid, ret;
	int status;

	pid = fork();
	if (pid < 0)
		return -1;
	if (pid == 0)
		child(kind, in_read_side);
	for (;;) {
		ret = waitpid(pid, &status, WNOHANG);
		if (ret == pid)
			return status;
		if (ret != 0)
			return -1;
		if (waited_ms >= (CHILD_TIMEOUT_S + 5) * 1000) {
			(void) kill(pid, SIGKILL);
			if (waitpid(pid, &status, 0) != pid)
				return -1;
			return status;
		}
		(void) poll(NULL, 0, 10);
		waited_ms += 10;
	}
}

static void test_outside(enum wait_kind kind)
{
	int status = run_child(kind, 0);

	ok(status != -1 && WIFEXITED(status) && WEXITSTATUS(status) == 0,
		"%s: %s outside of a read-side critical section returns",
		FLAVOR_NAME, wait_name[kind]);
}

static void test_inside(enum wait_kind kind)
{
	int status = run_child(kind, 1);

	ok(status != -1 && WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT,
		"%s: %s inside a read-side critical section aborts",
		FLAVOR_NAME, wait_name[kind]);
	if (status != -1 && WIFSIGNALED(status) && WTERMSIG(status) != SIGABRT)
		diag("child killed by signal %d (%s)", WTERMSIG(status),
			strsignal(WTERMSIG(status)));
}

int main(void)
{
	int kind;

	plan_tests(NR_TESTS);

	for (kind = 0; kind < NR_WAIT_KINDS; kind++)
		test_outside((enum wait_kind) kind);

	skip_start(!LIB_DEBUG_CHECKS, NR_WAIT_KINDS,
			"read-side checks need --enable-rcu-debug without NDEBUG");
	for (kind = 0; kind < NR_WAIT_KINDS; kind++)
		test_inside((enum wait_kind) kind);
	skip_end();

	return exit_status();
}
