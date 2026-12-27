"""Exact rational examples of the prescribed-node criterion.

This small reference implementation works with positive t and rational inputs.
It returns optimal observations, leaving recovery of algebraic nodes to the caller.
No Lean proof uses its output.
"""

from fractions import Fraction as Q
from math import prod

from check_boxes import interior, pencil


def best(x, a, left, right, t, z):
    """Return (cost, moment tuple) or None if the finite infimum is unattained."""
    x, a = tuple(map(Q, x)), tuple(map(Q, a))
    left, right, t, z = map(Q, (left, right, t, z))
    if not (len(x) == len(a) > 0 and all(w > 0 for w in a)):
        raise ValueError("Supply one positive weight for each of at least one node")
    if not (0 <= left < z < right and t > 0):
        raise ValueError("Require 0 <= left < target < right and positive scale")
    if not (left < x[0] and x[-1] < right and all(u < v for u, v in zip(x, x[1:]))):
        raise ValueError("Nodes must be strictly increasing and interior")

    m = tuple(sum(w * u ** k for u, w in zip(x, a)) for k in range(2 * len(x)))
    if z in x:
        return Q(0), m
    weights = [prod((t + v) / (v - u) for v in x if v != u) ** 2 / w
               for u, w in zip(x, a)]

    def response(y):
        return (t + y) * sum(b / (u - y) for b, u in zip(weights, x))

    r = response(z)
    if response(right) <= r <= response(left):
        return None
    s = 1 / r
    return abs(s), tuple(v + s * (-t) ** k for k, v in enumerate(m))


def cross_check(x, a, left, right, t, queries):
    """Compare with a direct determinant interpolation and localizing minors."""
    n = len(x)
    m = [sum(Q(w) * Q(u) ** k for u, w in zip(x, a)) for k in range(2 * n)]
    unit = [v + (-t) ** k for k, v in enumerate(m)]
    attained = unavailable = 0
    for z in queries:
        result = best(x, a, left, right, t, z)
        intercept = pencil(m, z, n)
        slope = pencil(unit, z, n) - intercept
        if not slope:
            assert intercept and result is None
            unavailable += 1
            continue
        step = -intercept / slope
        p = tuple(v + step * (-t) ** k for k, v in enumerate(m))
        assert pencil(p, z, n) == 0
        if interior(p, left, right):
            assert result == (abs(step), p)
            attained += 1
        else:
            assert result is None
            unavailable += 1
    return attained, unavailable


if __name__ == "__main__":
    center = ((1, 3), (1, 1), 0, 4, 1)
    grid = {Q(k, 20) for k in range(1, 80)} | {Q(19, 7)}
    for target in grid:
        assert (best(*center, target) is None) == (Q(9, 5) <= target <= Q(19, 7))
    assert best(*center, Q(14, 5))[0] == Q(9, 95)
    for case, queries in [
        (center, grid),
        (((1, 2, 5), (1, 3, 2), Q(3, 4), 7, 2), [Q(k, 12) for k in range(10, 84)]),
        (((1, 2, 3, 4), (2, 1, 2, 3), Q(1, 2), 5, Q(1, 2)),
         [Q(k, 10) for k in range(6, 50)]),
    ]:
        yes, no = cross_check(*case, queries)
        print(f"n={len(case[0])} attained={yes} unattained={no}")
