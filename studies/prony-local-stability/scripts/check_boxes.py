"""Exact finite checks for the geometric moment boxes. No Lean code depends on this file."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def det(rows):
    """Laplace expansion, practical for the small matrices below."""
    if not rows:
        return 1
    return sum((-1) ** j * entry * det([r[:j] + r[j + 1:] for r in rows[1:]])
               for j, entry in enumerate(rows[0]))


def pencil(m, z, size):
    return det([[m[i + j + 1] - z * m[i + j] for j in range(size)]
                for i in range(size)])


def interior(m, left, right):
    # Sylvester's criterion for the lower and upper localizing forms.
    return all(pencil(m, left, j) > 0 and (-1) ** j * pencil(m, right, j) > 0
               for j in range(1, len(m) // 2 + 1))


def check(x, a, left, right, t):
    """Compare cardinal formulas against determinants formed from raw moments."""
    n = len(x)
    m = [sum(w * u ** k for u, w in zip(x, a)) for k in range(2 * n)]
    cardinal = [prod((u + t) / (u - v) for u in x if u != v) for v in x]

    def response(z):
        return (t + z) * sum(c ** 2 / ((u - z) * w)
                             for c, u, w in zip(cardinal, x, a))

    limit = 1 / max(response(left), -response(right))

    # Compute all results before reducing so even the failing boxes are exhausted.
    count = 0
    for e in (limit / 2, limit, 2 * limit):
        axes = [{v - e * t ** k, v + e * t ** k} for k, v in enumerate(m)]
        results = [interior(p, left, right) for p in product(*axes)]
        count += len(results)
        assert all(results) == (e < limit), (n, t, e, limit)
        if e == limit:
            assert any(pencil(p, z, n) == 0 for p in product(*axes) for z in (left, right))

    # Include values near poles, exact endpoints of node ranges, and missed points.
    samples = {left + (right - left) * Q(j, 16) for j in range(1, 16)}
    samples.update(u + Q(sign, 10_000) for u in x for sign in (-1, 1))
    if (x, a, left, right, t) == ((1, 3), (1, 1), 0, 4, 1):
        assert limit == Q(3, 35)
        assert response(Q(13, 5)) == 0
        samples.add(Q(13, 5))
    signs = {-1: 0, 0: 0, 1: 0}
    for z in sorted(samples.difference(x)):
        assert left < z < right
        gain = abs(response(z))
        errors = {limit / 2}
        if gain * limit > 1:
            errors.add(1 / gain)
        for e in errors:
            lo = [v + e * (-t) ** k for k, v in enumerate(m)]
            hi = [v - e * (-t) ** k for k, v in enumerate(m)]
            pair = pencil(lo, z, n) * pencil(hi, z, n)
            assert (pair <= 0) == (e * gain >= 1), (n, t, z, e)
            assert (pair == 0) == (e * gain == 1), (n, t, z, e)
            signs[(pair > 0) - (pair < 0)] += 1
    assert all(signs.values()), (n, t, signs)
    print(f"n={n} t={t} radius={limit} corners={count} "
          f"determinant pairs (<,=,> zero)={tuple(signs.values())}")


if __name__ == "__main__":
    cases = [
        ((2,), (3,), 0, 4, 0),
        ((1, 3), (1, 1), 0, 4, 1),
        ((1, 2, 5), (1, 3, 2), Q(3, 4), 7, 2),
        ((1, 2, 3, 4), (2, 1, 2, 3), Q(1, 2), 5, Q(1, 2)),
    ]
    for nodes, weights, L, U, scale in cases:
        check(tuple(map(Q, nodes)), tuple(map(Q, weights)), Q(L), Q(U), Q(scale))
