// SPDX-FileCopyrightText: 2026 EfficiOS Inc.
//
// SPDX-License-Identifier: GPL-2.0-or-later

/*
 * Test the alignment helpers of urcu/align.h.
 */

#include <stdint.h>

#include <urcu/align.h>

#include "tap.h"

#define NR_TESTS	7

static
void test_integers(void)
{
	/* A 64-bit value with a 32-bit @align: the mask must be 64-bit. */
	uint64_t high = 1ULL << 40, v;
	int up = 1, down = 1, is = 1, i;

	for (i = 0; i <= 64; i++) {
		v = high + i;
		up &= CAA_ALIGN(v, 16U) == high + (i + 15) / 16 * 16;
		down &= CAA_ALIGN_DOWN(v, 16U) == high + i / 16 * 16;
		is &= CAA_IS_ALIGNED(v, 16U) == (i % 16 == 0);
	}
	ok(up, "CAA_ALIGN rounds up");
	ok(down, "CAA_ALIGN_DOWN rounds down");
	ok(is, "CAA_IS_ALIGNED");
	/* An array type needs a constant size. */
	ok(sizeof(char[CAA_ALIGN(13, 8)]) == 16,
		"CAA_ALIGN in a constant expression");
}

static
void test_pointers(void)
{
	static uint64_t area[32];
	/* First multiple of 64 in area, computed without the helpers. */
	char *base = (char *) area + (64 - (uintptr_t) area % 64) % 64;
	int up = 1, down = 1, is = 1, i;

	for (i = 0; i <= 64; i++) {
		char *p = base + i;

		up &= CAA_PTR_ALIGN(p, 64) == base + (i + 63) / 64 * 64;
		down &= CAA_PTR_ALIGN_DOWN(p, 64) == base + i / 64 * 64;
		is &= CAA_PTR_IS_ALIGNED(p, 64) == (i % 64 == 0);
	}
	ok(up, "CAA_PTR_ALIGN rounds up");
	ok(down, "CAA_PTR_ALIGN_DOWN rounds down");
	ok(is, "CAA_PTR_IS_ALIGNED");
}

int main(void)
{
	plan_tests(NR_TESTS);

	test_integers();
	test_pointers();

	return exit_status();
}
