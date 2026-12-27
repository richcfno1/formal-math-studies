"""Exact stress tests for the envelope and its ties. Outside Lean's trust base."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def line(s, h, z):
    slope = prod(z - i for i in s)
    intercept = sum(F(slope * h[i], (z - i) * prod(abs(i - j) for j in s if i != j))
                    for i in s)
    return slope, intercept


def opt(lines, a):
    v = {s: a * m + b for s, (m, b) in lines.items()}
    lo = min(v.values())
    return {s for s in v if v[s] == lo}


def check(grid, d, h):
    designs = list(combinations(grid, d))
    x, y = (dict((s, line(s, h, z)) for s in designs) for z in (grid[-1]+1, 1000))
    # Every switch is a crossing. Probe each crossing and each open piece.
    slopes = list(x.values())
    cuts = {F(0)} | {(b - c)/(n - m) for (m, b), (n, c) in combinations(slopes, 2)
                     if m != n and (b-c)/(n-m) > 0}
    order = sorted(cuts)
    cuts.update((a+b)/2 for a, b in zip(order, order[1:]))
    cuts.add(order[-1] + 1)
    prev = set()
    for a in sorted(cuts):
        now = opt(x, a)
        assert now == opt(y, a)
        for s, t in product(prev, now):
            assert all(i <= j for i, j in zip(s, t))
        for s, t in product(now, repeat=2):
            for f in (min, max):
                assert tuple(map(f, s, t)) in now
        prev = now
    return len(cuts)


if __name__ == "__main__":
    count = 0
    for grid in [(0, 1, 2, 3, 4), (-6, -1, 0, 3, 7)]:
        for d in range(1, len(grid)+1):
            for radii in product((0, 1, 5), repeat=len(grid)):
                count += check(grid, d, dict(zip(grid, radii)))
    print("Passed", count, "exact budget comparisons.")
