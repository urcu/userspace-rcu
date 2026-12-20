// SPDX-FileCopyrightText: 2026 EfficiOS Inc.
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * test_lfht_alloc.c
 *
 * Userspace RCU library - test the hash table with a custom allocator
 *
 * Check that the split counters are cache-line aligned, whatever the
 * allocator returns.  Its malloc() and calloc() return blocks which start
 * 16 bytes past a cache line.  The test runs three times:
 *
 * - with an aligned_alloc callback,
 * - with aligned_alloc set to NULL,
 * - with an aligned_alloc callback which returns NULL.
 *
 * The test reads the internal split_count field, so it has no C++ variant.
 */

#define _LGPL_SOURCE
#include <stdlib.h>
#include <string.h>

#include <urcu/align.h>
#include <urcu/urcu-mb.h>
#include <urcu/rculfhash.h>
#include "rculfhash-internal.h"

#include "tap.h"

#define NR_NODES	1000
#define MISALIGN	16

static unsigned long nr_alloc, nr_free;

/* Return a block which starts MISALIGN bytes past a cache line. */
static void *test_malloc(void *state __attribute__((__unused__)), size_t size)
{
	char *p;

	if (posix_memalign((void **) &p, CAA_CACHE_LINE_SIZE, size + MISALIGN))
		return NULL;
	nr_alloc++;
	return p + MISALIGN;
}

static void *test_calloc(void *state, size_t nmemb, size_t size)
{
	void *p = test_malloc(state, nmemb * size);

	if (p)
		memset(p, 0, nmemb * size);
	return p;
}

static void *test_realloc(void *state __attribute__((__unused__)),
		void *ptr __attribute__((__unused__)),
		size_t size __attribute__((__unused__)))
{
	return NULL;	/* Not used by the hash table. */
}

static void *test_aligned_alloc(void *state __attribute__((__unused__)),
		size_t alignment, size_t size)
{
	char *p;

	if (alignment > CAA_CACHE_LINE_SIZE)
		return NULL;
	if (posix_memalign((void **) &p, CAA_CACHE_LINE_SIZE, size))
		return NULL;
	nr_alloc++;
	return p;
}

static void *test_aligned_alloc_null(void *state __attribute__((__unused__)),
		size_t alignment __attribute__((__unused__)),
		size_t size __attribute__((__unused__)))
{
	return NULL;
}

static void test_free(void *state __attribute__((__unused__)), void *ptr)
{
	if (!ptr)
		return;
	nr_free++;
	/* Only a test_malloc() block starts past a cache line. */
	if (!CAA_PTR_IS_ALIGNED(ptr, CAA_CACHE_LINE_SIZE))
		ptr = (char *) ptr - MISALIGN;
	free(ptr);
}

struct test_node {
	struct cds_lfht_node node;
	unsigned long key;
};

static void run(const char *name, struct cds_lfht_alloc *alloc)
{
	struct test_node *nodes;
	struct cds_lfht *ht;
	long before, after;
	unsigned long count, i;

	nr_alloc = nr_free = 0;
	ht = cds_lfht_new_with_flavor_alloc(1, 1, 0, CDS_LFHT_ACCOUNTING,
			&urcu_mb_flavor, alloc, NULL);
	ok(ht != NULL, "%s: create", name);
	if (!ht)
		return;
	ok(ht->split_count != NULL &&
		CAA_PTR_IS_ALIGNED(ht->split_count, CAA_CACHE_LINE_SIZE),
		"%s: split counters are cache-line aligned", name);

	nodes = calloc(NR_NODES, sizeof(*nodes));
	urcu_mb_read_lock();
	for (i = 0; i < NR_NODES; i++) {
		nodes[i].key = i;
		cds_lfht_node_init(&nodes[i].node);
		cds_lfht_add(ht, i, &nodes[i].node);
	}
	cds_lfht_count_nodes(ht, &before, &count, &after);
	ok(count == NR_NODES && before == NR_NODES && after == NR_NODES,
		"%s: %lu nodes counted, split count %ld", name, count, before);
	for (i = 0; i < NR_NODES; i++)
		(void) cds_lfht_del(ht, &nodes[i].node);
	cds_lfht_count_nodes(ht, &before, &count, &after);
	urcu_mb_read_unlock();
	ok(count == 0 && before == 0, "%s: empty after removal", name);

	ok(cds_lfht_destroy(ht, NULL) == 0, "%s: destroy", name);
	ok(nr_alloc == nr_free, "%s: %lu blocks allocated, %lu freed",
		name, nr_alloc, nr_free);
	/* No other thread reads the table, so the nodes need no grace period. */
	free(nodes);
}

int main(void)
{
	struct cds_lfht_alloc with_aligned = {
		.malloc = test_malloc,
		.calloc = test_calloc,
		.realloc = test_realloc,
		.aligned_alloc = test_aligned_alloc,
		.free = test_free,
		.state = NULL,
	};
	struct cds_lfht_alloc without_aligned = with_aligned;
	struct cds_lfht_alloc aligned_null = with_aligned;

	without_aligned.aligned_alloc = NULL;
	aligned_null.aligned_alloc = test_aligned_alloc_null;

	plan_tests(18);
	urcu_mb_register_thread();
	run("aligned_alloc", &with_aligned);
	run("no aligned_alloc", &without_aligned);
	run("aligned_alloc returns NULL", &aligned_null);
	urcu_mb_unregister_thread();
	return exit_status();
}
