"""Independent exact finite tests. No output is imported into Lean."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement


def grids(inner, denominator):
    for xs in combinations_with_replacement(range(denominator + 1), inner):
        yield [F(0), *(F(x, denominator) for x in xs), F(1)]


def miss(q, i, j):
    return 1 - q[j - 1] + q[i]


def loss(p, q):
    return max((p[j] - p[i]) * miss(q, i, j)
               for i, j in combinations(range(len(p)), 2))


def obstruction(q):
    def requirement(points):
        points = (0, *points, len(q))
        a = [miss(q, i, j) for i, j in zip(points, points[1:])]
        return 1 / sum(1 / v for v in a) if min(a) > 0 else F(0)

    return max(requirement(c) for n in (1, 2)
               for c in combinations(range(1, len(q)), n))


def prices(q, r):
    p = [F(0)]
    for j in range(1, len(q) + 1):
        p.append(min([F(1)] + [p[i] + r / miss(q, i, j)
                               for i in range(j) if miss(q, i, j)]))
    return p


def needs(p, r):
    m = len(p) - 2
    d = {(i, j): 1 - r / (p[j + 1] - p[i])
         for i, j in combinations(range(m + 1), 2)
         if p[j + 1] - p[i] > r}
    prev = [F(0)] * (m + 1)
    yield prev
    for _ in range(m):
        curr = [F(0)]
        for k in range(1, m + 1):
            curr.append(max([curr[-1]] + [prev[i] + d[i, k] for i in range(k)
                                          if (i, k) in d]))
        yield curr
        prev = curr


def experiments():
    laws = triples = price_tests = feasible = 0
    for m in range(1, 7):
        for q in grids(m - 1, 8):
            r = obstruction(q)
            p = prices(q, r)
            assert r > F(1, 4) and p == sorted(p) and p[-1] == 1 and loss(p, q) == r
            pairs = max((1 - x) * y / (1 - x + y) for x, y in zip(q, q[1:]))
            triples += r > pairs
            laws += 1
    for m in range(1, 8):
        for p in grids(m, 8):
            gap = max(y - x for x, y in zip(p, p[1:]))
            for r in (F(3, 10), F(1, 3), F(3, 8)):
                if gap > r:
                    continue
                table = list(needs(p, r))
                q = table[-1].copy()
                price_tests += 1
                assert (q[-1] <= 1) == (table[min(5, m)][-1] <= 1)
                if q[-1] <= 1:
                    q[-1] = F(1)
                    assert loss(p, q) <= r
                    feasible += 1
    print(laws, "laws,", triples, "strict three-edge obstructions")
    print(price_tests, "price/budget pairs passing gaps,", feasible, "feasible")

    p = [F(k, 1000) for k in (0, 10, 313, 500, 687, 990, 1000)]
    table = list(needs(p, F(303, 1000)))
    assert table[4][-1] <= F(999, 1000) < 1 < table[5][-1]
    print("four and five exact packing maxima", table[4][-1], table[5][-1])

    def poly(r):
        return 1 - 7*r + 16*r**2 - 14*r**3 + 5*r**4

    l, u = F(3, 10), F(31, 100)
    for _ in range(50):
        d = (l + u) / 2
        if poly(d) > 0:
            l = d
        else:
            u = d
    assert poly(l) > 0 > poly(u)
    print("quartic bracket", l, u)

    for m in range(1, 101):
        q = [F(i, m) for i in range(m + 1)]
        p = [F(i, m + 1) for i in range(m + 2)]
        assert loss(p, q) == F((m + 1)**2 // 4, m * (m + 1))
    print("uniform slots 1 through 100 verified")


if __name__ == "__main__":
    experiments()
