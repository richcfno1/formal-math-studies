"""Independent integer checks of the constructions. Lean reads no generated data."""

from collections import Counter
from itertools import combinations
from math import comb


def plane(q):
    """Use prime orders only. The first part is the vertical direction."""
    return [(a,) + tuple((b-s*a) % q for s in range(q))
            for a in range(q) for b in range(q)]


def loads(rows, weights):
    out = [Counter() for _ in rows[0]]
    for x, w in zip(rows, weights, strict=True):
        for group, v in zip(out, x, strict=True):
            group[v] += w
    return out


def test(rows, holes, counts):
    q, t = len(rows[0])-1, len(holes)
    deleted = set(holes)
    occ = [Counter(x[i] for x in holes) for i in range(q+1)]
    peaks = [max(group.values()) for group in occ]
    total = sum(peaks)
    flat = all(len(set(group.values())) == 1 for group in occ)
    sparse = all(sum(k > 1 for k in group.values()) <= 1 and max(group.values()) <= 2
                 for group in occ)
    assert q+t <= total <= q+1+comb(t, 2)
    assert flat == (total == q+t)
    assert sparse == (total == q+1+comb(t, 2))
    counts["patterns"] += 1

    if not flat:
        i = next(j for j, group in enumerate(occ) if len(set(group.values())) > 1)
        lo = min(occ[i], key=occ[i].get)
        hi = max(occ[i], key=occ[i].get)
        weights = [0 if x in deleted else q+(x[i] == lo)-(x[i] == hi) for x in rows]
        assert min(weights) >= 0 and sum(weights) > q*(q*q-t)
        assert all(max(g.values()) <= q*q for g in loads(rows, weights))
        counts["transfers"] += 1

    if total < t*t:
        return
    # Scale all deficits by (total-t)*c, and row weights by q times that.
    c = peaks.count(1)
    assert c > 0
    budget = t*c
    scale = (total-t)*c
    price = total*c
    credit = [Counter() for _ in peaks]
    for i, k in enumerate(peaks):
        if k > 1:
            credit[i][max(occ[i], key=occ[i].get)] = budget

    for x in holes:
        spent = sum(credit[i][x[i]] for i, k in enumerate(peaks) if k > 1)
        assert spent < price and (price-spent) % c == 0
        for i, k in enumerate(peaks):
            if k == 1:
                credit[i][x[i]] = (price-spent)//c

    weights = [price-sum(credit[i][v] for i, v in enumerate(x)) for x in rows]
    assert all(w >= 0 and (x not in deleted or w == 0)
               for x, w in zip(rows, weights, strict=True))
    assert sum(weights) == q*(q*scale-budget)
    for i, group in enumerate(loads(rows, weights)):
        assert sum(credit[i].values()) == budget
        for v in range(q):
            assert group[v] == q*(scale-credit[i][v])
            assert not credit[i][v] or occ[i][v] == peaks[i]
    counts["optimal packings"] += 1


def strict_bound_example():
    """For four deleted rows in order three the general upper bound is loose."""
    rows = plane(3)
    holes = rows[:4]
    assert sum(max(Counter(x[i] for x in holes).values()) for i in range(4)) == 9
    active = rows[4:]
    assert len({x[0] for x in active}) == 2
    # Two units of packing, after rescaling by denominator two.
    w = [1, 1, 1, 1, 0]
    assert sum(w) == 4 and all(max(group.values()) == 2 for group in loads(active, w))


def check():
    strict_bound_example()
    counts = Counter()
    for q, limit in ((2, 4), (3, 9), (5, 3)):
        rows = plane(q)
        for t in range(1, limit+1):
            for holes in combinations(rows, t):
                test(rows, holes, counts)
    # Larger examples include a parabola meeting the occupancy condition
    # even though there are too many holes for the size-only test.
    rows = plane(17)
    for t in (4, 5):
        test(rows, [x for x in rows if x[0] == 0][:t], counts)
        s = {0, 1, 2, 4, 8} if t == 5 else {0, 1, 2, 4}
        test(rows, [x for x in rows if x[0] in s and x[1] == x[0]**2 % 17], counts)
    for key, value in sorted(counts.items()):
        print(f"{key}: {value}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization for the assertion checks.")
    check()
