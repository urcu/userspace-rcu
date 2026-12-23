// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Userspace RCU library - test dequeue from a lock-free queue while an
 * enqueue is in progress
 */

#include <urcu.h>
#include <urcu/rculfqueue.h>
#include <urcu/uatomic.h>

#include "tap.h"

/*
 * Do only the first step of an enqueue: link @node after the last node, and do
 * not move the tail. This is the state of the queue while another thread is
 * preempted in the middle of cds_lfq_enqueue_rcu().
 */
static void enqueue_link_only(struct cds_lfq_queue_rcu *q,
		struct cds_lfq_node_rcu *node)
{
	uatomic_store(&q->tail->next, node);
}

int main(void)
{
	struct cds_lfq_node_rcu nodes[2];
	struct cds_lfq_queue_rcu q;

	plan_tests(5);

	rcu_register_thread();
	cds_lfq_node_init_rcu(&nodes[0]);
	cds_lfq_node_init_rcu(&nodes[1]);
	cds_lfq_init_rcu(&q, call_rcu);

	rcu_read_lock();
	cds_lfq_enqueue_rcu(&q, &nodes[0]);
	/* The tail still points to node 0 after this. */
	enqueue_link_only(&q, &nodes[1]);
	ok(cds_lfq_dequeue_rcu(&q) == &nodes[0], "Dequeue node 0");
	ok(q.tail != &nodes[0], "The tail does not point to the dequeued node 0");
	ok(cds_lfq_dequeue_rcu(&q) == &nodes[1], "Dequeue node 1");
	ok(cds_lfq_dequeue_rcu(&q) == NULL, "The queue is empty");
	rcu_read_unlock();

	ok(!cds_lfq_destroy_rcu(&q), "Destroy the queue");
	rcu_unregister_thread();

	return exit_status();
}
