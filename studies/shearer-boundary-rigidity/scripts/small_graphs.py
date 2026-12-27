"""Exploratory small-graph cross-check. Requires mpmath. No proof depends on this script."""

from functools import cache
from itertools import combinations

import mpmath as mp


def graphs(n):
    """Yield closed neighborhoods and diameter for each connected labeled graph."""
    edges = list(combinations(range(n), 2))
    full = (1 << n) - 1
    for mask in range(1 << len(edges)):
        closed = [1 << i for i in range(n)]
        for k, (i, j) in enumerate(edges):
            if (mask >> k) & 1:
                closed[i] |= 1 << j
                closed[j] |= 1 << i
        balls = closed.copy()
        for d in range(1, n):
            if min(balls) == full:
                yield closed, d
                break
            balls = [sum(1 << i for i, c in enumerate(closed) if c & ball)
                     for ball in balls]


def independent(closed):
    """Enumerate independent masks separately from the deletion recurrence."""
    sets = []
    for mask in range(1 << len(closed)):
        if all(not (mask & (1 << i)) or mask & c == 1 << i
               for i, c in enumerate(closed)):
            sets.append(mask)
    return sets


@cache
def roots(coefficients):
    return sorted(mp.polyroots(coefficients[::-1], extraprec=160, maxsteps=1000), key=abs)


def check(closed, diameter):
    n = len(closed)
    full = (1 << n) - 1
    sets = independent(closed)
    coeff = [0] * (max(s.bit_count() for s in sets) + 1)
    for s in sets:
        coeff[s.bit_count()] += (-1)**s.bit_count()
    first, *rest = roots(tuple(coeff))
    assert mp.im(first) == 0 and first > 0
    assert all(abs(z) > first for z in rest)
    for z in rest:
        assert 4 * n**2 * abs(z - first)**2 >= first**(diameter + 3)
        assert 36 * n**3 * (abs(z) - first) >= first**(diameter + 3)

    # Recompute all induced values by deleting the lowest-index vertex.
    values = [mp.mpf(1)]
    for mask in range(1, full + 1):
        v = (mask & -mask).bit_length() - 1
        values.append(values[mask ^ (1 << v)] - first * values[mask & ~closed[v]])
    assert abs(values[-1]) < mp.mpf("1e-40") and min(values[:-1]) > 0
    for mask in range(full):
        missing = [i for i in range(n) if not (mask & (1 << i))]
        if len(missing) >= 2:
            best = max(values[mask | (1 << i)] for i in missing)
            assert best**2 + mp.mpf("1e-40") >= first**(diameter + 1) * values[mask]**2


if __name__ == "__main__":
    mp.mp.dps = 55
    for n, expected in [(2, 1), (3, 4), (4, 38), (5, 728), (6, 26704)]:
        count = 0
        roots.cache_clear()
        for neighborhoods, diameter in graphs(n):
            check(neighborhoods, diameter)
            count += 1
        assert count == expected
        print(f"n={n}, graphs={count}, distinct polynomials={roots.cache_info().currsize}")
