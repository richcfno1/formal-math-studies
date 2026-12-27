"""Exact rational tests of overlapping station arrays and cost bounds."""
from fractions import Fraction as Q
from math import comb
from random import Random

from shapes import partitions, good


def rank(rows, d):
    basis = {}
    for row in rows:
        a = list(map(Q, row))
        for i in range(d):
            if not a[i]:
                continue
            if i not in basis:
                basis[i] = [x / a[i] for x in a]
                break
            a = [x - a[i]*y for x, y in zip(a, basis[i])]
    return len(basis)


def trial(rng):
    d = rng.randint(1, 6)
    m = rng.randint(2, 7)
    stations = []
    for _ in range(m):
        nodes = rng.sample(range(-2, 4), rng.choice([1, 1, 2]))
        stations.append({x: rng.choice([1, 1, 2, 3]) for x in nodes})
    rows = [[[comb(j, k)*x**(j-k) if j >= k else 0 for j in range(d)]
             for x, depth in station.items() for k in range(depth)]
            for station in stations]
    keep = rng.sample(range(m), rng.randint(1, m))
    signs = {i: rng.choice([1, -1]) for i in keep}

    def reach(s):
        return sum(max([stations[i].get(x, 0) for i in keep if signs[i] == s] + [0])
                   for x in range(-2, 4))

    # Pair variables are the original coefficients of two degree-bounded signals.
    # A pair with these signs lies in the nullspace of this matrix.
    a = [r + [-signs[i]*v for v in r] for i in keep for r in rows[i]]
    k = rank(a, 2*d)
    assert k == min(d, reach(1)) + min(d, reach(-1))
    # A real linear space lies in the union of two subspaces iff it lies in one.
    trivial = False
    for sign in (1, -1):
        b = [[int(j == i) for j in range(d)] +
             [-sign*int(j == i) for j in range(d)] for i in range(d)]
        trivial |= rank(a+b, 2*d) == k
    assert trivial == (max(reach(1), reach(-1)) >= d)
    return trivial


def plans():
    count = 0
    for d in range(1, 9):
        for t in range(1, d+1):
            if d % t:
                continue
            k = d//t
            for r in range(3):
                predicted = 2*d + r*t
                limit = 2*k + r
                # For fixed sizes disjoint supports give the most information.
                # A cheaper design could be padded by enlarging one station.
                if predicted <= 24:
                    assert not any(good(d, r+1, s) for s in partitions(predicted-1)
                                   if len(s) <= limit)
                    assert good(d, r+1, (t,)*limit)
                    if r:
                        assert all(s == (t,)*limit for s in partitions(predicted)
                                   if len(s) <= limit and good(d, r+1, s))
                    count += 1
    return count


if __name__ == "__main__":
    rng = Random(498286)
    print("Trivial signed kernels among 1200 trials", sum(trial(rng) for _ in range(1200)))
    print("Constrained design comparisons", plans())
