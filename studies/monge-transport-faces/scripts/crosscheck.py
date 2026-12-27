"""Exact finite checks for the Monge study, independent of Lean.

Enumerate transport tables and measure a probe by directly minimizing
over admissible tables. No optimizer, solver library or curvature formula
is used to produce the observations.
"""

from fractions import Fraction
from itertools import accumulate, product
from collections import Counter


def margins(total, size):
    if size == 1:
        yield (total,)
    else:
        for first in range(1, total - size + 2):
            for rest in margins(total - first, size - 1):
                yield (first,) + rest


def tables(a, b):
    if len(a) == 1:
        yield b
        return
    for row in product(*(range(min(a[0], v) + 1) for v in b)):
        if sum(row) == a[0]:
            residual = tuple(x - y for x, y in zip(b, row))
            for rest in tables(a[1:], residual):
                yield row + rest


def invert(matrix):
    n = len(matrix)
    work = [list(map(Fraction, row)) + [Fraction(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next(k for k in range(j, n) if work[k][j])
        work[j], work[pivot] = work[pivot], work[j]
        row = work[j] = [x / work[j][j] for x in work[j]]
        for k, old in enumerate(work):
            if k != j:
                work[k] = [x - old[j]*y for x, y in zip(old, row)]
    return [row[n:] for row in work]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def check(a, b, stats):
    n, m = len(a), len(b)
    cells = list(product(range(n), range(m)))
    cuts = list(product(range(n-1), range(m-1)))
    x, y = list(accumulate(a)), list(accumulate(b))
    plans = list(tables(a, b))
    stats["marginal pairs"] += 1
    stats["tables"] += len(plans)
    probes = [i*m + j + (1 if x[i] <= y[j] else m) for i, j in cuts]
    assert len(set(probes)) == len(cuts)

    def costs(w):
        # Include nonzero row and column potentials.
        c = [2*i - j - sum(t for t, (k, l) in zip(w, cuts) if i <= k and j <= l)
             for i, j in cells]
        values = [dot(c, p) for p in plans]
        base = min(values)
        return [v - base for v in values]

    def force(vals, h):
        return [min(v for v, p in zip(vals, plans) if p[e] >= h)
                for e in range(n*m)]

    def quota_check(w, vals):
        # A simultaneous floor built from a feasible plan. Compute the
        # minimal value directly and compare with the cut expansion.
        low = tuple((v + 1) // 2 for v in plans[len(plans)//2])
        measured = min(s for p, s in zip(plans, vals)
                       if all(i >= j for i, j in zip(p, low)))
        expected = 0
        for wt, (k, l) in zip(w, cuts):
            r = sum(low[:(k+1)*m])
            c = sum(t for t, (_, j) in zip(low, cells) if j <= l)
            z = sum(t for t, (i, j) in zip(low, cells) if i <= k and j <= l)
            expected += wt*(min(x[k], y[l]) - z - min(x[k]-r, y[l]-c))
        assert measured == expected
        stats["simultaneous quotas"] += 1

    trials = []
    for mask in product((0, 1), repeat=len(cuts)):
        w = [(i+1)*bit for i, bit in enumerate(mask)]
        vals = costs(w)
        quota_check(w, vals)
        trials.append((w, vals))

    for h in range(1, min(a+b)+1):
        columns = [force(costs([int(i == j) for j in cuts]), h) for i in cuts]
        inv = invert([[col[e] for col in columns] for e in probes])
        stats["invertible systems"] += 1
        separated = all(x[i] == y[j] or abs(x[i]-y[j]) >= h for i, j in cuts)
        if not separated:
            stats["near coincidences"] += 1
        for w, vals in trials:
            response = force(vals, h)
            recovered = [dot(row, [response[e] for e in probes]) for row in inv]
            assert recovered == w
            for wt, (i, j) in zip(w, cuts):
                k = i*m + j
                delta = response[k+1] + response[k+m] - response[k] - response[k+m+1]
                assert delta == wt*(h + max(0, h-abs(x[i]-y[j])))
            if separated:
                for e, loss in enumerate(response):
                    assert (loss == 0) == any(p[e] and v == 0 for p, v in zip(plans, vals))
                for p, v in zip(plans, vals):
                    assert h*v <= dot(p, response) <= 2*h*v
                stats["face checks"] += 1
            stats["inverse checks"] += 1


def main():
    stats = Counter()
    for n, m in product((2, 3), repeat=2):
        for total in range(max(n, m), 8):
            for a in margins(total, n):
                for b in margins(total, m):
                    check(a, b, stats)
    for key, value in stats.items():
        print(f"{key}: {value}")
    print("PASS")


if __name__ == "__main__":
    main()
