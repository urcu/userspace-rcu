// SPDX-FileCopyrightText: 2009 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
// SPDX-FileCopyrightText: 2009 Paul E. McKenney, IBM Corporation.
//
// SPDX-License-Identifier: LGPL-2.1-or-later

#ifndef _URCU_DEFER_H
#define _URCU_DEFER_H

/*
 * Userspace RCU header - deferred execution
 *
 * This header is meant to be included indirectly through a liburcu
 * flavor header.
 */

#include <stdlib.h>
#include <pthread.h>

#ifdef __cplusplus
extern "C" {
#endif

/*
 * Note: the defer_rcu() API is currently EXPERIMENTAL. It may change in the
 * future.
 *
 * Important !
 *
 * Each thread queuing memory reclamation must be registered with
 * rcu_defer_register_thread(). rcu_defer_unregister_thread() should be
 * called before the thread exits.
 *
 * *NEVER* use defer_rcu() within a RCU read-side critical section, because this
 * primitive need to call synchronize_rcu() if the thread queue is full.
 * With the mb, memb and bp flavors, debug builds (--enable-rcu-debug)
 * abort on such a call. They abort even when the queue is not full.
 *
 * The other functions below must not be called within a RCU read-side critical
 * section either. They can wait for a grace period, or for a mutex whose owner
 * waits for one. The same debug builds abort on such a call, even when no
 * callback is queued.
 *
 * With the QSBR flavor, each function below can act as a quiescent state of
 * the calling thread, including defer_rcu(). After the call, do not use
 * RCU-protected pointers which were read before it.
 *
 * A callback queued with defer_rcu() runs in the defer thread, which the
 * library creates. It can also run in a thread which calls defer_rcu(),
 * rcu_defer_barrier(), rcu_defer_barrier_thread() or
 * rcu_defer_unregister_thread(). An internal mutex is held while it runs. So
 * a callback must not:
 *
 * - call the functions below,
 * - take a lock which a thread can hold while that thread calls one of them.
 *
 * With the QSBR, mb and memb flavors, a callback must not read RCU-protected
 * data other than its argument, even within a read-side critical section. The
 * defer thread is not a registered reader, so grace periods do not wait for it.
 */

extern void defer_rcu(void (*fct)(void *p), void *p);

/*
 * Thread registration for reclamation.
 */
extern int rcu_defer_register_thread(void);
extern void rcu_defer_unregister_thread(void);
extern void rcu_defer_barrier(void);
extern void rcu_defer_barrier_thread(void);

#ifdef __cplusplus
}
#endif

#endif /* _URCU_DEFER_H */
