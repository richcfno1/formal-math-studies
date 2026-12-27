"""Rational cross-checks for the prevalence and median theorems.

Python 3.10+. All arithmetic uses ordinary fractions. The independent oracle
uses monomial elimination on squared loadings, without any signed graph.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def caps(p, bands):
    return [p*(1-p)*min(1, b/p, (1-a)/(1-p))**2 for a, b in bands]


def oracle(p, bands, edges):
    # A row (r, t) means prod(x[i]**(2*r[i])) <= t for positive x.
    n = len(bands)
    rows = {}

    def add(r, t):
        if any(r):
            rows[r] = min(rows.get(r, t), t)
            return True
        return t >= 1

    for i, t in enumerate(caps(p, bands)):
        add(tuple(int(i == j) for j in range(n)), t)
    for i, j, lo, hi in edges:
        r = tuple(int(i == k or j == k) for k in range(n))
        if lo is not None:
            add(tuple(-v for v in r), 1/lo**2)
        if hi is not None:
            add(r, hi**2)
    for _ in range(n):
        neg = [(r, t) for r, t in rows.items() if r[-1] < 0]
        pos = [(r, t) for r, t in rows.items() if r[-1] > 0]
        rows = {r[:-1]: t for r, t in rows.items() if r[-1] == 0}
        for (a, c), (b, d) in product(neg, pos):
            r = tuple(b[-1]*x-a[-1]*y for x, y in zip(a[:-1], b[:-1]))
            if not add(r, c**b[-1]*d**(-a[-1])):
                return False
    return True


def closure(n, edges):
    # Multiplicative weights exp(length). Omitted entries are unreachable.
    d = {(i, i): Q(1) for i in range(2*n)}

    def relax(i, j, w):
        if (i, j) not in d or w < d[i, j]:
            d[i, j] = w

    for i, j, lo, hi in edges:
        for a, b in [(i, j), (j, i)]:
            if lo is not None:
                relax(a, n+b, 1/lo)
            if hi is not None:
                relax(n+a, b, hi)
    nodes = range(2*n)
    for k in nodes:
        for i in nodes:
            if (i, k) in d:
                for j in nodes:
                    if (k, j) in d:
                        relax(i, j, d[i, k]*d[k, j])
        if any(d[i, i] < 1 for i in nodes):
            return None
    return d


def test(p, bands, d):
    if d is None:
        return False
    n = len(bands)
    for (i, j), c in d.items():
        if i >= n or j < n:
            continue
        a, b = bands[i]
        A, B = bands[j-n]
        w = 1/c
        if w > min(Q(1, 4), b*(1-A), B*(1-a), p*(1-p)):
            return False
        if p < max(w/(w+(1-a)*(1-A)), w/(1-a), w/(1-A)):
            return False
        if p > min(b*B/(w+b*B), 1-w/b, 1-w/B):
            return False
    return True


def lift(p, bands, d):
    # Exponentiate twice the unsigned wave. Symmetrization gives
    # x[i]**4 directly as a ratio of two rational values.
    n = len(bands)
    u = caps(p, bands)
    m = max(1/(c*c*u[j-n]) for (i, j), c in d.items() if min(i, j) >= n)
    v = u + [m]*n
    w = [min(v[k]*d[k, i]**2 for k in range(2*n) if (k, i) in d)
         for i in range(2*n)]
    return p, [w[i]/w[i+n] for i in range(n)]


def check_witness(p, x, bands, edges):
    assert 0 < p < 1
    assert all(0 < a <= b*b for a, b in zip(x, caps(p, bands)))
    for i, j, lo, hi in edges:
        if lo is not None:
            assert lo**4 <= x[i]*x[j]
        if hi is not None:
            assert x[i]*x[j] <= hi**4


def median(*values):
    return sorted(values)[1]


def main():
    rng = Random(316260)
    checked = lifted = medians = 0
    for n in range(1, 9):
        for trial in range(24):
            bands = [sorted((Q(rng.randrange(1, 20), 20),
                             Q(rng.randrange(1, 20), 20))) for _ in range(n)]
            edges = []
            for i, j in combinations(range(n), 2):
                if rng.random() < .55:
                    lo = Q(rng.randrange(1, 18), 200) if rng.random() < .8 else None
                    hi = Q(rng.randrange(1, 41), 200) if rng.random() < .7 else None
                    edges.append((i, j, lo, hi))
            d = closure(n, edges)
            models = []
            for p in (Q(1, 10), Q(1, 3), Q(1, 2), Q(3, 5), Q(9, 10)):
                ok = test(p, bands, d)
                assert ok == oracle(p, bands, edges)
                checked += 1
                if ok:
                    v = lift(p, bands, d)
                    check_witness(*v, bands, edges)
                    models.append(v)
                    lifted += 1
            for three in combinations(models, 3):
                p = median(*(t[0] for t in three))
                x = [median(*v) for v in zip(*(t[1] for t in three))]
                check_witness(p, x, bands, edges)
                medians += 1
    print(checked, "comparisons,", lifted, "witnesses,", medians, "median laws")
    for t in (Q(1, 8), Q(1, 100), Q(1, 5)):
        bands = [(Q(0), Q(1))]*4
        for c in (3*t*t, 4*t*t, 8*t*t):
            edges = [(0, 1, t, None), (1, 2, None, c), (2, 3, t, None)]
            d = closure(4, edges)
            for k in range(1, 40):
                p = Q(k, 40)
                assert test(p, bands, d) == (max(t, t*t/c) <= p*(1-p))
    print("351 four-test chain cases passed")


if __name__ == "__main__":
    main()
