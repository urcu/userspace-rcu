// SPDX-FileCopyrightText: 2018 Michael Jeanson <mjeanson@efficios.com>
//
// SPDX-License-Identifier: LGPL-2.1-or-later

#ifndef _URCU_UTILS_H
#define _URCU_UTILS_H

/*
 * Userspace RCU library internal utils
 */

#include <signal.h>

#include <urcu/config.h>

#define urcu_stringify(a) _urcu_stringify(a)
#define _urcu_stringify(a) #a

#define max_t(type, x, y)				\
	({						\
		type __max1 = (x);              	\
		type __max2 = (y);              	\
		__max1 > __max2 ? __max1: __max2;	\
	})

#define min_t(type, x, y)				\
	({						\
		type __min1 = (x);              	\
		type __min2 = (y);              	\
		__min1 <= __min2 ? __min1: __min2;	\
	})

/*
 * Initialize @mask with the signals to block in the threads created by the
 * library. Return 0 on success, -1 on error.
 *
 * The caller must apply @mask with SIG_BLOCK before it creates the thread. The
 * thread then also blocks the signals which the caller already blocks.
 *
 * Block the signals sent to the process, so that they are delivered to the
 * threads of the application, or to its signalfd.
 *
 * Do not block the synchronous signals, which the kernel sends to a thread
 * because of what it executes, such as an invalid memory access. If the thread
 * blocks such a signal, the kernel kills the process without running the
 * handler of the application.
 */
static inline int urcu_thread_sigmask_init(sigset_t *mask)
{
	if (sigfillset(mask) || sigdelset(mask, SIGBUS) ||
			sigdelset(mask, SIGFPE) || sigdelset(mask, SIGILL) ||
			sigdelset(mask, SIGSEGV) || sigdelset(mask, SIGSYS) ||
			sigdelset(mask, SIGTRAP))
		return -1;
	return 0;
}

#endif /* _URCU_UTILS_H */
