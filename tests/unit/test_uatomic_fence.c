// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Userspace RCU library - test that CMM_SEQ_CST_FENCE is a compiler barrier
 */

#include <signal.h>
#include <stdlib.h>
#include <sys/time.h>

#include <urcu/uatomic.h>

#include "tap.h"

#define TICK_US		10000
#define NR_TICKS	100

/* Not atomic nor volatile: only a compiler barrier forces a new load. */
static int stop;
static int target;
static volatile sig_atomic_t nr_ticks;

/* Ask the loop to stop. */
static void handler(int sig __attribute__((__unused__)))
{
	stop = 1;
	nr_ticks++;
}

static void set_timer(int us)
{
	struct itimerval timer = {
		.it_interval = { .tv_usec = us },
		.it_value = { .tv_usec = us },
	};

	if (setitimer(ITIMER_REAL, &timer, NULL))
		abort();
}

/*
 * The loop must load "stop" again after each atomic operation. If it does not,
 * it only ends after NR_TICKS. "nr_ticks" is volatile, so the compiler always
 * loads it again, but this does not force a new load of "stop".
 */
#define test_loop(name, operation)				\
do {								\
	stop = 0;						\
	nr_ticks = 0;						\
	set_timer(TICK_US);					\
	while (!stop && nr_ticks < NR_TICKS)			\
		operation;					\
	set_timer(0);						\
	ok(nr_ticks < NR_TICKS, "%s", name);			\
} while (0)

int main(void)
{
	plan_tests(3);

	if (signal(SIGALRM, handler) == SIG_ERR)
		abort();
	test_loop("uatomic_store",
		uatomic_store(&target, 1, CMM_SEQ_CST_FENCE));
	test_loop("uatomic_add_mo",
		uatomic_add_mo(&target, 1, CMM_SEQ_CST_FENCE));
	test_loop("uatomic_load",
		(void) uatomic_load(&target, CMM_SEQ_CST_FENCE));

	return exit_status();
}
