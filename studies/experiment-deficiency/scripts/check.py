"""Exact small checks for the simulation frontier. No Lean proof reads this file."""

from fractions import Fraction as Q
from itertools import product


def check_binary(n, r):
    """Exhaust channels with rows (a/r,1-a/r). A median minimizes the L1 loss."""
    count = 0
    for a in product(range(r + 1), repeat=n):
        cols = (a, tuple(r - x for x in a))
        m = [sum(rank) for rank in zip(*(sorted(v, reverse=True) for v in cols))]
        d = sum(max(0, t - r) for t in m)
        assert min(sum(abs(t - q) for t in a) for q in range(r + 1)) == d
        collision = sum(Q(sum(t**2 for t in v), sum(v)) for v in cols if sum(v))
        assert sum(t**2 for t in m) <= collision * r * n and collision <= m[0]
        k = min(n // 2, (n * r - d) // r)
        assert r + Q(d**2, k * (n - k) * r) <= collision <= r + d
        count += 1
    return count


def recover(n, d, c):
    """Construct posterior shapes with a common sign cut and interpolate costs."""
    u = Q(1, n)
    k = min(n // 2, int(n * (1 - d)))
    low = [u - d / (n - k)] * (n - k)
    m = [u + d / k] * k + low
    if c > m[0]:
        spike = [u + d] + [u] * (k - 1) + low
        t = (c - m[0]) / (spike[0] - m[0])
        m = [(1 - t) * a + t * b for a, b in zip(m, spike)]
    h = sum(a**2 for a in m)
    assert h <= c <= m[0]
    s = (c - h) / (m[0] - h) if m[0] != h else 0
    shapes = [(1 - s, m)]
    for j in range(1, n + 1):
        mass = j * (m[j - 1] - (m + [0])[j])
        shapes.append((s * mass, [Q(1, j)] * j + [0] * (n - j)))
    # Integrate all cyclic relabelings using their common shape.
    assert all(w >= 0 and sum(p) == 1 and min(p) >= 0 for w, p in shapes)
    assert sum(w for w, p in shapes) == 1
    assert sum(w * sum(a**2 for a in p) for w, p in shapes) == c
    ranks = [sum(w * p[i] for w, p in shapes) for i in range(n)]
    assert ranks == m and sum(max(t - u, 0) for t in ranks) == d


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("binary channels", sum(check_binary(n, 4) for n in range(2, 7)))
    count = 0
    for n in range(2, 14):
        for step in range(4 * (n - 1) + 1):
            d = Q(step, 4 * n)
            cmin = min(Q(1, n) + d**2 * Q(n, k * (n - k))
                       for k in range(1, n) if d <= Q(n - k, n))
            cmax = Q(1, n) + d
            for t in (0, Q(1, 4), Q(1, 2), Q(3, 4), 1):
                recover(n, d, cmin + t * (cmax - cmin))
                count += 1
    print("inverse constructions", count)
