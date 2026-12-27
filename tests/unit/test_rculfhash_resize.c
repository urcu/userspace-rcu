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
#include <poll.h>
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

/*
 * The hashes of these nodes share all their bits but the highest ones. The
 * nodes stay in one chain at any size which the table can reach.
 */
#define NR_COLLIDING	16
/* Enough nodes for a table to grow, with well spread hashes. */
#define NR_SPREAD	10000
/*
 * The largest size which long chains can request without CDS_LFHT_ACCOUNTING.
 * See check_resize().
 */
#define CHAIN_MAX_SIZE	(1UL << 18)

static struct cds_lfht_node nodes[NR_SPREAD];

/* Wait until the worker thread has no resize to do. */
static void wait_resize(struct cds_lfht *ht)
{
	do {
		(void) poll(NULL, 0, 10);
	} while (uatomic_load(&ht->size) != uatomic_load(&ht->resize_target));
}

static void test_auto_resize(void)
{
	unsigned long size, count, i;
	long before, after;
	struct cds_lfht *ht;

	/* The maximum bounds the memory use if the limit does not work. */
	ht = cds_lfht_new(1, 1, 8 * CHAIN_MAX_SIZE, CDS_LFHT_AUTO_RESIZE, NULL);
	if (!ht)
		abort();
	for (i = 0; i < NR_COLLIDING; i++) {
		rcu_read_lock();
		cds_lfht_add(ht, (i + 1) << (CAA_BITS_PER_LONG - 5), &nodes[i]);
		rcu_read_unlock();
		wait_resize(ht);
	}
	size = uatomic_load(&ht->size);
	ok(size <= CHAIN_MAX_SIZE, "%d colliding nodes give %lu buckets (limit %lu)",
		NR_COLLIDING, size, CHAIN_MAX_SIZE);

	rcu_read_lock();
	cds_lfht_count_nodes(ht, &before, &count, &after);
	rcu_read_unlock();
	ok(count == NR_COLLIDING && !before && !after,
		"No approximate count without CDS_LFHT_ACCOUNTING (%ld, %ld)",
		before, after);

	for (i = 0; i < NR_COLLIDING; i++) {
		rcu_read_lock();
		if (cds_lfht_del(ht, &nodes[i]))
			abort();
		rcu_read_unlock();
	}
	synchronize_rcu();
	ok(!cds_lfht_destroy(ht, NULL), "Destroy the table");

	ht = cds_lfht_new(1, 1, 0, CDS_LFHT_AUTO_RESIZE, NULL);
	if (!ht)
		abort();
	for (i = 0; i < NR_SPREAD; i++) {
		rcu_read_lock();
		cds_lfht_add(ht, i, &nodes[i]);
		rcu_read_unlock();
	}
	wait_resize(ht);
	size = uatomic_load(&ht->size);
	ok(size > 1, "%d spread nodes give %lu buckets", NR_SPREAD, size);
	for (i = 0; i < NR_SPREAD; i++) {
		rcu_read_lock();
		if (cds_lfht_del(ht, &nodes[i]))
			abort();
		rcu_read_unlock();
	}
	wait_resize(ht);
	ok(uatomic_load(&ht->size) == size,
		"The table does not shrink without CDS_LFHT_ACCOUNTING");
	synchronize_rcu();
	ok(!cds_lfht_destroy(ht, NULL), "Destroy the table");
}

int main(void)
{
	plan_tests(NR_RESIZES + 1 + 6);

	(void) alarm(TIMEOUT_S);
	rcu_register_thread();
	test_explicit_resize();
	test_auto_resize();
	rcu_unregister_thread();

	return exit_status();
}
