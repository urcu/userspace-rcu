// SPDX-FileCopyrightText: 2021 Simon Marchi <simon.marchi@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * This file is meant to verify that headers are compatible with both C and
 * C++.  It includes all exported headers and is compiled as C and C++ source.
 */

#ifndef DYNAMIC_LINK_TEST
# define _LGPL_SOURCE
#endif

#include <urcu/arch.h>
#include <urcu/call-rcu.h>
#include <urcu/cds.h>
#include <urcu/compiler.h>
#include <urcu/debug.h>
#include <urcu/defer.h>
#include <urcu/flavor.h>
#include <urcu/futex.h>
#include <urcu/hlist.h>
#include <urcu/lfstack.h>
#include <urcu/list.h>
#include <urcu/pointer.h>
#include <urcu/rcuhlist.h>
#include <urcu/rculfhash.h>
#include <urcu/rculfqueue.h>
#include <urcu/rculfstack.h>
#include <urcu/rculist.h>
#include <urcu/ref.h>
#include <urcu/syscall-compat.h>
#include <urcu/system.h>
#include <urcu/tls-compat.h>
#include <urcu/uatomic.h>
#include <urcu/urcu-bp.h>
#include <urcu/urcu.h>
#include <urcu/urcu-mb.h>
#include <urcu/urcu-memb.h>
#include <urcu/urcu-qsbr.h>
#include <urcu/wfcqueue.h>
#include <urcu/wfqueue.h>
#include <urcu/wfstack.h>

#include "tap.h"

struct my_tls_struct {
	int int1;
	char char1;
	void *void1;
};

static DEFINE_URCU_TLS(int, my_tls_int);
static DEFINE_URCU_TLS(struct my_tls_struct, my_tls_struct);

static void test_lfstack(void)
{
	const struct cds_lfs_head *head;
	const struct cds_lfs_node *iter;
	struct cds_lfs_node node;
	struct cds_lfs_stack s;
	int count = 0;

	cds_lfs_init(&s);
	ok(cds_lfs_empty(&s), "cds_lfs_empty");

	/* The iterator accepts a const head. */
	cds_lfs_node_init(&node);
	(void) cds_lfs_push(&s, &node);
	head = __cds_lfs_pop_all(&s);
	cds_lfs_for_each(head, iter)
		count++;
	ok(count == 1, "cds_lfs_for_each on a const head");

	/* The iterator evaluates the head once: it does not pop twice. */
	(void) cds_lfs_push(&s, &node);
	cds_lfs_for_each(__cds_lfs_pop_all(&s), iter)
		count++;
	ok(count == 2, "cds_lfs_for_each evaluates the head once");
}

static void test_wfstack(void)
{
	struct cds_wfs_stack s;

	cds_wfs_init(&s);
	ok(cds_wfs_empty(&s), "cds_wfs_empty");
}

static void test_wfcqueue(void)
{
	struct cds_wfcq_head head;
	struct cds_wfcq_tail tail;

	cds_wfcq_init(&head, &tail);
	ok(cds_wfcq_empty(&head, &tail), "cds_wfcq_empty");
	cds_wfcq_destroy(&head, &tail);
}

static
void test_build_cds_list_head_init(void)
{
	/* Test that the CDS_LIST_HEAD_INIT macro builds correctly.  */
	struct struct_with_list {
		struct cds_list_head head;
	};

	struct struct_with_list list = {
		.head = CDS_LIST_HEAD_INIT(list.head),
	};
}

static
void test_urcu_tls(void)
{
	URCU_TLS(my_tls_int) = 1;
	URCU_TLS(my_tls_struct).int1 = 1;
	URCU_TLS(my_tls_struct).char1 = 'a';
	URCU_TLS(my_tls_struct).void1 = NULL;
}

struct an_opaque_struct;
struct a_clear_struct
{
	int x;
};

static
void test_build_rcu_dereference(void)
{
	static struct an_opaque_struct *opaque = NULL;
	static struct an_opaque_struct *const opaque_const = NULL;
	static struct a_clear_struct *clear = NULL;
	static struct a_clear_struct *const clear_const = NULL;

	(void) rcu_dereference(opaque);
	(void) rcu_dereference(opaque_const);
	(void) rcu_dereference(clear);
	(void) rcu_dereference(clear_const);
}

/* The pointed-to type can be const or volatile. */
static
void test_build_rcu_pointer_const(void)
{
	static const struct a_clear_struct value = { 1 };
	static const struct a_clear_struct *p_const;
	static volatile struct a_clear_struct *p_volatile;
	const struct a_clear_struct *old_const;
	volatile struct a_clear_struct *old_volatile;

	rcu_assign_pointer(p_const, &value);
	ok(rcu_dereference(p_const) == &value, "rcu_assign_pointer to const");
	rcu_set_pointer(&p_const, NULL);
	ok(rcu_dereference(p_const) == NULL, "rcu_set_pointer to const");
	old_const = rcu_cmpxchg_pointer(&p_const, NULL, &value);
	ok(old_const == NULL && rcu_dereference(p_const) == &value,
		"rcu_cmpxchg_pointer to const");
	old_const = rcu_xchg_pointer(&p_const, NULL);
	ok(old_const == &value && rcu_dereference(p_const) == NULL,
		"rcu_xchg_pointer to const");

	rcu_assign_pointer(p_volatile, NULL);
	old_volatile = rcu_cmpxchg_pointer(&p_volatile, NULL, NULL);
	ok(old_volatile == NULL, "rcu_cmpxchg_pointer to volatile");
	old_volatile = rcu_xchg_pointer(&p_volatile, NULL);
	ok(old_volatile == NULL, "rcu_xchg_pointer to volatile");
}

int main(void)
{
	plan_tests(11);

	test_lfstack();
	test_wfstack();
	test_wfcqueue();
	test_build_cds_list_head_init();
	test_urcu_tls();
	test_build_rcu_dereference();
	test_build_rcu_pointer_const();

	return exit_status();
}
