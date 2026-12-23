// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Userspace RCU library - test the removal of a list element next to a new one
 *
 * A reader must only see initialized elements while an updater adds an
 * element, then removes the one before it.
 *
 * x86 keeps stores in order, so the test always passes there. To check the
 * ordering on x86, build the library and this test with
 * --enable-compiler-atomic-builtins and -fsanitize=thread.
 */

#include <pthread.h>
#include <stdlib.h>

#include <urcu.h>
#include <urcu/call-rcu.h>
#include <urcu/compiler.h>
#include <urcu/rculist.h>
#include <urcu/uatomic.h>

#include "tap.h"

#define NR_UPDATES	20000
#define VALUE		42

struct item {
	int value;
	struct cds_list_head node;
	struct rcu_head rcu_head;
};

static CDS_LIST_HEAD(list);
static int stop;

static void free_item(struct rcu_head *head)
{
	free(caa_container_of(head, struct item, rcu_head));
}

static struct item *new_item(void)
{
	struct item *item = calloc(1, sizeof(*item));

	if (!item)
		abort();
	item->value = VALUE;
	return item;
}

/*
 * Count the wrong values, and the traversals which find an empty list. The
 * list is never empty, because the updater adds an element before it removes
 * one.
 */
static void *reader_thread(void *arg)
{
	unsigned long *nr_errors = arg;

	rcu_register_thread();
	while (!uatomic_load(&stop)) {
		struct item *item;
		int nr_items = 0;

		rcu_read_lock();
		cds_list_for_each_entry_rcu(item, &list, node) {
			nr_items++;
			if (item->value != VALUE)
				(*nr_errors)++;
		}
		rcu_read_unlock();
		if (!nr_items)
			(*nr_errors)++;
	}
	rcu_unregister_thread();
	return NULL;
}

int main(void)
{
	unsigned long nr_errors = 0;
	struct item *old, *item;
	pthread_t reader;
	int i;

	plan_tests(2);

	rcu_register_thread();
	old = new_item();
	cds_list_add_rcu(&old->node, &list);
	if (pthread_create(&reader, NULL, reader_thread, &nr_errors))
		abort();
	for (i = 0; i < NR_UPDATES; i++) {
		item = new_item();
		cds_list_add_rcu(&item->node, &old->node);
		cds_list_del_rcu(&old->node);
		call_rcu(&old->rcu_head, free_item);
		old = item;
	}
	uatomic_store(&stop, 1);
	if (pthread_join(reader, NULL))
		abort();

	ok(!nr_errors, "The reader only sees initialized elements");
	ok(list.next == &old->node && list.prev == &old->node &&
		old->node.next == &list && old->node.prev == &list,
		"The list has the last element only");

	cds_list_del_rcu(&old->node);
	call_rcu(&old->rcu_head, free_item);
	rcu_barrier();
	rcu_unregister_thread();

	return exit_status();
}
