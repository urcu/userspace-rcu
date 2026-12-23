// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Userspace RCU library - test the registration of defer_rcu() threads
 */

#include <poll.h>

#include <urcu.h>
#include <urcu/defer.h>
#include <urcu/uatomic.h>

#include "tap.h"

#define NR_REGISTER	2
#define TIMEOUT_MS	10000

static int nr_called;

static void callback(void *p __attribute__((__unused__)))
{
	uatomic_inc(&nr_called);
}

/*
 * Wait until the defer thread has run @nr callbacks. Return 0 if it did not
 * within TIMEOUT_MS.
 */
static int wait_callbacks(int nr)
{
	int i;

	for (i = 0; i < TIMEOUT_MS; i++) {
		if (uatomic_read(&nr_called) == nr)
			return 1;
		(void) poll(NULL, 0, 1);
	}
	return 0;
}

int main(void)
{
	int i;

	plan_tests(2 * NR_REGISTER);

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

	return exit_status();
}
