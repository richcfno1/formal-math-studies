"""Replay the supplementary 39/400 interval search in the proof guide.

Every cell is a closed dyadic interval. A split covers both halves, including
their common endpoint. All endpoints, lengths and function values are stored
as integers in units of 1/D. The search uses no external data or floating
point. This is an independent calculation outside the Lean proof of 1/10.
"""

from collections import Counter
from math import isqrt
from typing import NamedTuple


D = 1800 * 2**32
DENSITY = 39 * D // 400
BUDGET = 2 * D // 75
if 400 * DENSITY != 39 * D or 75 * BUDGET != 2 * D:
    raise ArithmeticError("The common denominator must represent both constants")


class Cell(NamedTuple):
    lo: int
    width: int
    left_value: int
    right_value: int

    @property
    def hi(self):
        return self.lo + self.width

    @property
    def lower(self):
        """Lower bound on L from its affine truncation."""
        return min(self.left_value, self.right_value)

    def halves(self):
        total = self.left_value + self.right_value + self.width
        if self.width <= D >> 29 or self.width % 2 or total % 2:
            raise ArithmeticError(f"Insufficient precision for {self}")
        half, mid = self.width // 2, total // 2
        return (
            Cell(self.lo, half, self.left_value, mid),
            Cell(self.lo + half, half, mid, self.right_value),
        )


def exclude(z, p, q):
    """Return a reason to exclude the entire box or None to bisect it."""
    if z.lo > p.hi or p.lo > q.hi or 3 * q.lo > D:
        return "order"

    # Lower bounds for t and C in (P3). Python // rounds towards minus infinity.
    t = max(0, q.lo - p.hi)
    cost = z.lower // 2 + p.lower // 6 + q.lower // 12 + t // 18
    if cost > BUDGET or (
        cost + D // 12 + p.lo // 4 + z.lo // 2 + t // 12 > BUDGET + DENSITY
    ):
        return "cost"

    # The correction is applied to a lower bound for S0, using monotonicity
    # of the entire expression for S. Defer boxes without a positive bound.
    s0 = D // 3 - p.hi - 10 * (BUDGET - cost)
    if s0 <= 0:
        return None
    s = s0 + max(0, min((s0 + p.lo) // 2, (D // 4 - p.hi - s0) // 5))
    if s + p.hi > D // 3:
        raise ArithmeticError("Inconsistent lower estimate for S")

    # Lower bound for the maximum singleton mass in (P7). A nonpositive
    # numerator gives no exclusion here. Round the subtracted ratio up.
    num = max(0, p.lo - z.hi)**2 + (p.lo + z.lo) * s - 4 * z.hi * (D - p.lo)
    if num > 0:
        largest = min((p.lo + z.lo) // 2, num // (2 * s + p.hi - z.lo))
        if largest > 0:
            denom = largest + z.lo
            x = max(0, s - (D * z.hi + denom - 1) // denom)
            if (s + p.lo + largest) * denom > 3 * D * z.hi:
                return "vertex"
            if (x + p.lo) * (s + p.lo + largest) > D * (
                3 * (p.hi - largest) + q.hi - p.lo
            ):
                return "star"

    # Test the gap on the entire box before using either large-pair test.
    # The product and discriminant are scaled by D squared.
    product = p.hi * (D - s - p.lo)
    if 2 * s**2 <= 9 * product:
        return None
    root = (s + isqrt(s**2 - 4 * product)) // 2
    if root**3 > 4 * z.hi * D**2:
        return "triple"
    if 3 * (root + p.lo) * (root + p.lo - z.hi) > D * (
        3 * (p.hi + z.hi) + 2 * (q.hi - p.lo)
    ):
        return "pair"
    return None


def certify():
    unit = Cell(0, D, 0, -2 * D)
    stack = [(unit, unit, unit)]
    counts = Counter()
    nodes = 0
    while stack:
        box = stack.pop()
        nodes += 1
        reason = exclude(*box)
        if reason is not None:
            counts[reason] += 1
            continue
        # The priority affects the size of the tree, never the exclusions.
        k = max(range(3), key=lambda i: box[i].width * (16, 2, 1)[i])
        for child in box[k].halves():
            stack.append(box[:k] + (child,) + box[k + 1:])

    leaves = sum(counts.values())
    if 2 * leaves != nodes + 1:
        raise ArithmeticError("Incomplete binary tree")
    print(f"39/400 parameter search excluded all {leaves} leaves in {nodes} nodes")
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    certify()
