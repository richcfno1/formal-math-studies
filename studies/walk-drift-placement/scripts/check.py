"""Exact checks via linear systems and explicit weighted pairs of retained sites."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def bellman(tau, ratios, x):
    # Transient-state first-step equations with an absorbing right endpoint.
    n = x[-1]
    marks = dict(zip(x[1:-1], ratios))
    mat = [[Q(0) for _ in range(n+1)] for _ in range(n)]
    for i, row in enumerate(mat):
        row[i] = row[-1] = Q(1)
        odds = tau * marks.get(i, 1) if i else Q(0)
        p = 1 / (1+odds)
        if i:
            row[i-1] -= 1-p
        if i+1 < n:
            row[i+1] -= p
    for i in range(n):
        v = mat[i][i]
        mat[i] = [a/v for a in mat[i]]
        for j in range(n):
            if i != j and mat[j][i]:
                mat[j] = [a - mat[j][i]*b for a, b in zip(mat[j], mat[i])]
    return mat[0][-1]


def rate_weights(ratios):
    r = (Q(0),) + ratios + (Q(0),)
    return [(i, j, (1-r[i])*(1-r[j])*prod(r[i+1:j]))
            for i, j in combinations(range(len(r)), 2)]


def check_landscape(tau, ratios, last):
    k = len(ratios)
    weights = rate_weights(ratios)
    slope = [1 + 2*sum(tau**s for s in range(1, t+1)) for t in range(last)]
    H = [sum(slope[:d]) for d in range(last+1)]
    best = []
    count = 0
    for n in range(k+1, last+1):
        layouts = [(0,) + u + (n,) for u in combinations(range(1, n), k)]
        F = {x: bellman(tau, ratios, x) for x in layouts}
        val = min(F.values())
        minimizers = [x for x in layouts if F[x] == val]
        for x in layouts:
            assert F[x] == sum(w*H[x[j]-x[i]] for i, j, w in weights)
            local = True
            for step, bits in product((-1, 1), product((0, 1), repeat=k)):
                e = (0,) + tuple(step*t for t in bits) + (0,)
                y = tuple(a+b for a, b in zip(x, e))
                if y not in F:
                    continue
                delta = 0
                for i, j, w in weights:
                    d, v = x[j]-x[i], e[j]-e[i]
                    delta += w*(slope[d-1]*v + 2*tau**d*max(0, v))
                assert F[y]-F[x] == delta
                local &= delta >= 0
            assert local == (F[x] == val)
        for x, y in product(minimizers, layouts):
            loss = 0
            for i, j, w in weights:
                d = abs((x[j]-x[i])-(y[j]-y[i]))
                loss += w*d*(d-1)
            assert F[y]-F[x] >= min(tau, 1)**n * loss
        if all(0 < r < 1 for r in ratios):
            assert len(minimizers) <= k+1
            for x, y in combinations(minimizers, 2):
                assert all(0 <= b-a <= 1 for a, b in zip(x, y))
            for m, _, old in best:
                for x, y in product(old, minimizers):
                    assert all(0 <= b-a <= n-m for a, b in zip(x, y))
        if len(best) >= 2:
            assert best[-2][1] + val - 2*best[-1][1] >= prod(ratios)*2*tau**(n-1)
        best.append((n, val, minimizers))
        count += len(F)
    return count


def check_saturation():
    count = 0
    for k, b, t in product(range(5), (1, 2), (1, 2)):
        n0 = k+1+2*b
        n = t*n0+1
        ratios = (Q(b, b+1),)*k
        weights = rate_weights(ratios)
        expected = {tuple(t*(i+b)+(i > r) for i in range(1, k+1)) for r in range(k+1)}
        bound = (2*t*(2*b+1)+1)*n - (t*t*(2*b+1)+t)*n0
        got = set()
        for u in combinations(range(1, n), k):
            x = (0,)+u+(n,)
            value = sum(w*(x[j]-x[i])**2 for i, j, w in weights)
            assert value >= bound
            if value == bound:
                got.add(u)
            count += 1
        assert got == expected
    return count


def singleton_trap():
    r = (Q(1, 3), Q(2, 3))
    F = {(i, j): bellman(Q(2, 3), r, (0, i, j, 8))
         for i, j in combinations(range(1, 8), 2)}
    assert F[4, 6] == Q(429440, 19683)
    assert all(F[p] > F[4, 6] for p in ((3, 6), (5, 6), (4, 5), (4, 7)))
    assert min(F.values()) == F[3, 5] == Q(427568, 19683)


if __name__ == "__main__":
    total = 0
    for t, k in product((Q(2, 3), Q(1), Q(3, 2)), range(5)):
        for rs in {(Q(1, 2),)*k, tuple(Q(1+i%2, 3) for i in range(k)),
                   tuple(Q(i % 3, 2) for i in range(k))}:
            total += check_landscape(t, rs, 8)
    print(total, "layouts checked by linear systems")
    print(check_saturation(), "layouts checked for saturation")
    singleton_trap()
    print("strict single-coordinate trap checked")
