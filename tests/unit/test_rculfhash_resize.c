// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Userspace RCU library - test the size of a hash table after a resize
 */

#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <limits.h>
#include <stdlib.h>
#include <unistd.h>

#include <urcu.h>
#include <urcu/rculfhash.h>
#include <urcu/uatomic.h>

/* For the size of the table. */
#include "rculfhash-internal.h"

#include "tap.h"

/* Kill the test after this time, in case a resize never ends. */
#define TIMEOUT_S	60

#define MAX_BUCKETS	4096UL

static const struct {
	unsigned long request, size;
} resizes[] = {
	{ 0, 1 },
	{ 3, 4 },
	{ 1000, 1024 },
	{ 1024, 1024 },
	{ 5, 8 },
	{ 4095, 4096 },
	{ 1, 1 },
	{ 5000, MAX_BUCKETS },
	{ ULONG_MAX, MAX_BUCKETS },
};

#define NR_RESIZES	(sizeof(resizes) / sizeof(resizes[0]))

static void test_explicit_resize(void)
{
	struct cds_lfht *ht;
	unsigned int i;

	ht = cds_lfht_new(1, 1, MAX_BUCKETS, 0, NULL);
	if (!ht)
		abort();
	for (i = 0; i < NR_RESIZES; i++) {
		unsigned long size;

		cds_lfht_resize(ht, resizes[i].request);
		size = uatomic_load(&ht->size);
		ok(size == resizes[i].size, "Resize to %lu gives %lu buckets (want %lu)",
			resizes[i].request, size, resizes[i].size);
	}
	ok(!cds_lfht_destroy(ht, NULL), "Destroy the table");
}

int main(void)
{
	plan_tests(NR_RESIZES + 1);

	(void) alarm(TIMEOUT_S);
	rcu_register_thread();
	test_explicit_resize();
	rcu_unregister_thread();

	return exit_status();
}
