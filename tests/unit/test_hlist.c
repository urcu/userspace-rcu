// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Userspace RCU library - test the removal of the first hlist element
 */

#include <urcu/hlist.h>

#include "tap.h"

#define NR_NODES	3

/*
 * Remove the first element, and return the new first element. This is not
 * inlined, so that the compiler does not know the content of the list.
 */
static __attribute__((__noinline__))
struct cds_hlist_node *del_first(struct cds_hlist_head *head)
{
	cds_hlist_del(head->next);
	return head->next;
}

int main(void)
{
	struct cds_hlist_node nodes[NR_NODES];
	struct cds_hlist_head head;
	int i;

	plan_tests(NR_NODES);

	CDS_INIT_HLIST_HEAD(&head);
	for (i = 0; i < NR_NODES; i++)
		cds_hlist_add_head(&nodes[i], &head);

	/* The last node added is the first element. */
	for (i = NR_NODES - 1; i >= 0; i--)
		ok(del_first(&head) == (i ? &nodes[i - 1] : NULL),
			"Head after the removal of node %d", i);

	return exit_status();
}
