"""Exact finite experiments for the path-law theorem. Standard library only."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from random import Random


def clean(d):
    return {q: w for q, w in d.items() if w}


def operator(data, m, x, h, *, inverse=False):
    """Apply the ladder kernel or its signed inverse to an atomic law."""
    out = defaultdict(Q)
    for path, weight in data.items():
        z, y = m, x
        for i, target in enumerate(path):
            p = (y - h(z)) / (target - h(z))
            assert 0 < p <= 1
            if inverse:
                p = 1 / p
            stop = path[:i] + (z,) * (len(path) - i)
            out[stop] += weight * (1 - p)
            weight *= p
            z = y = target
        out[path] += weight
    assert sum(out.values()) == sum(data.values())
    return clean(out)


def marginals(law, i):
    row = defaultdict(Q)
    for path, weight in law.items():
        row[path[i]] += weight
    return clean(row)


def coupling_test():
    # Same one-date marginals. The second coupling needs a negative coefficient.
    h = lambda _: Q(0)
    good = {(1, 1): Q(1, 2), (1, 2): Q(1, 4), (2, 2): Q(1, 8), (2, 4): Q(1, 8)}
    bad = {(1, 1): Q(1, 2), (1, 2): Q(1, 8), (2, 2): Q(1, 4), (1, 4): Q(1, 8)}
    assert all(marginals(good, i) == marginals(bad, i) for i in range(2))
    assert operator(good, 1, 1, h, inverse=True) == {(2, 4): Q(1, 2), (1, 2): Q(1, 2)}
    assert operator(bad, 1, 1, h, inverse=True)[1, 1] == Q(-1, 4)
    available = 1 - 2 * marginals(bad, 0)[2]
    required = sum(z * w for (y, z), w in bad.items() if y == 1 and z > y)
    assert (available, required) == (Q(1, 2), Q(3, 4))

    floor = lambda z: Q(z) / 2
    best = {(2, 4): Q(1)}
    law = operator(best, 1, 1, floor)
    assert law == {(1, 1): Q(2, 3), (2, 2): Q(2, 9), (2, 4): Q(1, 9)}
    assert sum(z * w for (_, z), w in law.items()) == Q(14, 9)
    signed = operator(best, 1, 1, floor, inverse=True)
    assert signed == {(1, 1): -2, (2, 2): -6, (2, 4): 9}
    assert sum(map(abs, signed.values())) == 17


def tree(rand, n, m, x, h, cap):
    """Sample a martingale tree directly by mixing two fair binary forks."""
    if not n:
        return {(): Q(1)}
    out = defaultdict(Q)
    for _ in range(2):
        lo = x - (x - h(m)) * Q(rand.randrange(5), 4)
        hi = x + (cap - x) * Q(rand.randrange(5), 4)
        p = (x - lo) / (hi - lo) if lo < hi else Q(1)
        assert p * hi + (1 - p) * lo == x
        for y, mass in ((hi, p / 2), (lo, (1 - p) / 2)):
            if mass:
                z = max(m, y)
                assert h(z) <= y <= z <= cap
                for tail, w in tree(rand, n - 1, z, y, h, cap).items():
                    out[(z,) + tail] += mass * w
    return clean(out)


def tree_test():
    rand = Random(41208)
    count = 0
    for h in (lambda m: m / 3, lambda m: m / 2 if m <= 2 else Q(-1)):
        for x in (Q(3, 4), Q(1)):
            for n in range(1, 5):
                for _ in range(10):
                    law = tree(rand, n, Q(1), x, h, Q(4))
                    weights = operator(law, Q(1), x, h, inverse=True)
                    assert min(weights.values()) > 0 and sum(weights.values()) == 1
                    assert operator(weights, Q(1), x, h) == law
                    count += 1
    return count


def grid_test():
    cases = paths = 0
    m = Q(1)
    for n in range(1, 5):
        for r in (Q(3, 2), Q(2)):
            cap = r**n
            geometric = tuple(r**i for i in range(1, n + 1))
            grid = sorted({m + i * (cap - m) / 6 for i in range(7)} | set(geometric))
            for a in (Q(1, 3), Q(1, 2), Q(3, 4)):
                def h(z):
                    return a * z
                for x in (m, (m + h(m)) / 2):
                    q = (1 - a) * r / (r - a)
                    value = (x - (x - a * m) * q**n) / a
                    minimum = (x - a * m) * q**n / ((1 - a) * cap)
                    for path in combinations_with_replacement(grid, n):
                        paths += 1
                        atom = {path: Q(1)}
                        law = operator(atom, m, x, h)
                        assert operator(law, m, x, h, inverse=True) == atom
                        payoff = sum(p[-1] * w for p, w in law.items())
                        signed = operator(atom, m, x, h, inverse=True)
                        norm = sum(map(abs, signed.values()))
                        assert operator(signed, m, x, h) == atom
                        assert payoff <= value and (payoff == value) == (path == geometric)
                        bound = 2 / minimum - 1
                        assert norm <= bound and (norm == bound) == (path == geometric)
                    cases += 1
    return cases, paths


if __name__ == "__main__":
    coupling_test()
    cases, paths = grid_test()
    print(f"{cases} parameter choices, {paths} grid plans, {tree_test()} trees, coupling test passed")
