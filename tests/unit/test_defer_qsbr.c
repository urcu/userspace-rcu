// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Userspace RCU library - test that an online QSBR thread can call the
 * urcu_qsbr_defer_*() functions while the defer thread waits for a grace period
 */

#include <poll.h>
#include <pthread.h>
#include <stdlib.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include <urcu/uatomic.h>
#include <urcu/urcu-qsbr.h>

#include "tap.h"

#define DEFER_THREAD_MS	500
#define TIMEOUT_S	10

enum operation {
	BARRIER,
	BARRIER_THREAD,
	REGISTER,
	UNREGISTER,
};

static const char * const operation_names[] = {
	[BARRIER] = "urcu_qsbr_defer_barrier",
	[BARRIER_THREAD] = "urcu_qsbr_defer_barrier_thread",
	[REGISTER] = "urcu_qsbr_defer_register_thread",
	[UNREGISTER] = "urcu_qsbr_defer_unregister_thread",
};

static int callback_queued, thread_exit;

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

static void callback(void *p __attribute__((__unused__)))
{
}

/* Queue a callback, which the defer thread runs after a grace period. */
static void *queue_thread(void *arg)
{
	if (urcu_qsbr_defer_register_thread())
		abort();
	urcu_qsbr_defer_rcu(callback, NULL);
	set_flag(&callback_queued);
	wait_flag(&thread_exit);
	urcu_qsbr_defer_unregister_thread();
	return arg;
}

/*
 * Call the function while this thread is online, and while the defer thread
 * waits for a quiescent state of this thread. SIGALRM kills the process if it
 * hangs.
 */
static void run_operation(enum operation operation)
{
	pthread_t thread;

	alarm(TIMEOUT_S);
	if (operation != REGISTER && urcu_qsbr_defer_register_thread())
		abort();
	urcu_qsbr_register_thread();
	if (pthread_create(&thread, NULL, queue_thread, NULL))
		abort();
	wait_flag(&callback_queued);
	/* Let the defer thread start to wait for the grace period. */
	(void) poll(NULL, 0, DEFER_THREAD_MS);

	switch (operation) {
	case BARRIER:
		urcu_qsbr_defer_barrier();
		break;
	case BARRIER_THREAD:
		urcu_qsbr_defer_barrier_thread();
		break;
	case REGISTER:
		if (urcu_qsbr_defer_register_thread())
			abort();
		break;
	case UNREGISTER:
		urcu_qsbr_defer_unregister_thread();
		break;
	}
	if (!urcu_qsbr_read_ongoing())
		abort();

	urcu_qsbr_unregister_thread();
	if (operation != UNREGISTER)
		urcu_qsbr_defer_unregister_thread();
	set_flag(&thread_exit);
	if (pthread_join(thread, NULL))
		abort();
}

int main(void)
{
	size_t i;

	plan_tests(CAA_ARRAY_SIZE(operation_names));

	for (i = 0; i < CAA_ARRAY_SIZE(operation_names); i++) {
		int status = -1;
		pid_t pid;

		pid = fork();
		if (!pid) {
			run_operation((enum operation) i);
			_exit(0);
		}
		ok(pid > 0 && waitpid(pid, &status, 0) == pid &&
			WIFEXITED(status) && !WEXITSTATUS(status),
			"%s() returns, and the thread is still online",
			operation_names[i]);
	}

	return exit_status();
}
