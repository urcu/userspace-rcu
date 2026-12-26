// SPDX-FileCopyrightText: 2026 Mathieu Desnoyers <mathieu.desnoyers@efficios.com>
//
// SPDX-License-Identifier: LGPL-2.1-or-later

#ifndef _URCU_ALIGN_H
#define _URCU_ALIGN_H

/*
 * Alignment helpers.  They behave like those of the Linux kernel.
 *
 * @align must be a power of two, and must fit in the type of @v.  It may
 * be evaluated more than once.  @v and @p are evaluated once.
 *
 * Rounding up does not check for overflow.
 */

#include <stdint.h>	/* for uintptr_t */

/* CAA_ALIGN - Round the integer @v up to a multiple of @align. */
#define CAA_ALIGN(v, align)						\
	_CAA_ALIGN_MASK(v, (__typeof__(v)) (align) - 1)
#define _CAA_ALIGN_MASK(v, mask)	(((v) + (mask)) & ~(mask))

/* CAA_ALIGN_DOWN - Round the integer @v down to a multiple of @align. */
#define CAA_ALIGN_DOWN(v, align)	((v) & ~((__typeof__(v)) (align) - 1))

/* CAA_IS_ALIGNED - True if the integer @v is a multiple of @align. */
#define CAA_IS_ALIGNED(v, align)					\
	(((v) & ((__typeof__(v)) (align) - 1)) == 0)

/*
 * CAA_PTR_ALIGN - Round the pointer @p up to a multiple of @align bytes.
 * CAA_PTR_ALIGN_DOWN - Round the pointer @p down to a multiple of @align.
 * CAA_PTR_IS_ALIGNED - True if the address @p is a multiple of @align.
 *
 * The first two return the type of @p.  There, @p must be a pointer, not
 * an array: pass &array[0].
 */
#define CAA_PTR_ALIGN(p, align)						\
	((__typeof__(p)) CAA_ALIGN((uintptr_t) (p), align))
#define CAA_PTR_ALIGN_DOWN(p, align)					\
	((__typeof__(p)) CAA_ALIGN_DOWN((uintptr_t) (p), align))
#define CAA_PTR_IS_ALIGNED(p, align)					\
	CAA_IS_ALIGNED((uintptr_t) (p), align)

#endif /* _URCU_ALIGN_H */
