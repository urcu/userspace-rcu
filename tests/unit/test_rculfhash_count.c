// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Userspace RCU library - test that a small hash table grows while its
 * approximate node count is negative
 */

#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <poll.h>
#include <sched.h>
#include <stdlib.h>

#include <urcu.h>
#include <urcu/rculfhash.h>
#include <urcu/uatomic.h>

/* For the size and the approximate node count of the table. */
#include "rculfhash-internal.h"

#include "tap.h"

/*
 * Each CPU adds to the global count once per 1024 additions, and subtracts from
 * it once per 1024 deletions. With NR_ADD additions on each of two CPUs, and
 * NR_DEL deletions on one of them, only the deletions reach the global count.
 */
#define NR_ADD		600
#define NR_DEL		1024
/* NR_ADD + NR_GROW_ADD is below 1024: the global count stays negative. */
#define NR_GROW_ADD	400

#define TIMEOUT_MS	10000

static struct cds_lfht_node nodes[2 * NR_ADD + NR_GROW_ADD];

#if defined(HAVE_SCHED_SETAFFINITY) && defined(CPU_SET)
/*
 * Store in @cpus two CPUs on which the thread can run. Return 0 if there are
 * fewer than two.
 */
static int find_cpus(int *cpus)
{
	cpu_set_t set;
	int cpu, nr = 0;

	if (sched_getaffinity(0, sizeof(set), &set))
		return 0;
	for (cpu = 0; cpu < CPU_SETSIZE && nr < 2; cpu++) {
		if (CPU_ISSET(cpu, &set))
			cpus[nr++] = cpu;
	}
	return nr == 2;
}

static void run_on(int cpu)
{
	cpu_set_t set;

	CPU_ZERO(&set);
	CPU_SET(cpu, &set);
	if (sched_setaffinity(0, sizeof(set), &set))
		abort();
}
#else
static int find_cpus(int *cpus __attribute__((__unused__)))
{
	return 0;
}

static void run_on(int cpu __attribute__((__unused__)))
{
}
#endif

/* Spread the nodes over the buckets. */
static unsigned long hash_node(unsigned int i)
{
	return i * 2654435761UL;
}

static void add_nodes(struct cds_lfht *ht, unsigned int begin, unsigned int nr)
{
	unsigned int i;

	for (i = begin; i < begin + nr; i++) {
		rcu_read_lock();
		cds_lfht_add(ht, hash_node(i), &nodes[i]);
		rcu_read_unlock();
	}
}

static void del_nodes(struct cds_lfht *ht, unsigned int begin, unsigned int nr)
{
	unsigned int i;

	for (i = begin; i < begin + nr; i++) {
		rcu_read_lock();
		if (cds_lfht_del(ht, &nodes[i]))
			abort();
		rcu_read_unlock();
	}
}

/* Return 0 if the table still has a single bucket after TIMEOUT_MS. */
static int wait_grow(struct cds_lfht *ht)
{
	int i;

	for (i = 0; i < TIMEOUT_MS; i++) {
		if (uatomic_read(&ht->size) > 1)
			return 1;
		(void) poll(NULL, 0, 1);
	}
	return 0;
}

int main(void)
{
	unsigned int nr_nodes = 2 * NR_ADD;
	struct cds_lfht *ht;
	int cpus[2];

	if (!find_cpus(cpus))
		return plan_skip_all("Needs two CPUs and sched_setaffinity()");

	plan_tests(3);

	rcu_register_thread();
	ht = cds_lfht_new(1, 1, 0, CDS_LFHT_AUTO_RESIZE | CDS_LFHT_ACCOUNTING, NULL);
	if (!ht)
		abort();

	run_on(cpus[0]);
	add_nodes(ht, 0, NR_ADD);
	run_on(cpus[1]);
	add_nodes(ht, NR_ADD, NR_ADD);
	del_nodes(ht, 0, NR_DEL);

	skip_start(uatomic_read(&ht->count) >= 0, 2, "No per-CPU node count");
	cds_lfht_resize(ht, 1);
	ok(uatomic_read(&ht->size) == 1, "Table has a single bucket");

	run_on(cpus[0]);
	add_nodes(ht, nr_nodes, NR_GROW_ADD);
	nr_nodes += NR_GROW_ADD;
	ok(wait_grow(ht), "Table grows with a negative node count (%ld)",
		uatomic_read(&ht->count));
	skip_end();

	del_nodes(ht, NR_DEL, nr_nodes - NR_DEL);
	ok(!cds_lfht_destroy(ht, NULL), "Destroy the table");
	rcu_unregister_thread();

	return exit_status();
}
