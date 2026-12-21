"""Local independent-set calculations for the supplementary argument."""
from functools import cache
from math import comb
from itertools import combinations, permutations

WEIGHTS = {
    6: (
        "111111 111222 011222 111122 112222 011111 222233 122222 "
        "122333 222333 122233 112233 033334 122223 111112 223334 "
        "223344 233445 244556 333344 234445 112333 699acd 444556 "
        "345566 222223 123333 122344 113333 223333 113344 335667 "
        "122334 123334 444455 001111 022233 022334 012222"
    ),
    7: "1111111 1111222 1111122 0011222"
}


def vectors(n):
    for pattern in WEIGHTS[n].split():
        assert len(pattern) == n
        for perm in sorted(set(permutations(pattern))):
            yield tuple(int(a, 16) for a in perm)


def inequality(edges, weights):
    """Return a violated cut for one point, or None for a certificate."""
    n = len(weights)
    total = sum(weights)
    N = 1 << n
    assert total > 0 and all(w >= 0 for w in weights)
    for i in range(n):
        bit = 1 << i
        allowed = [s for s in range(N) if not s & bit and
                   not any(bit & e and e & ~(s | bit) == 0 for e in edges)]
        profit = {s: 2*sum(w for j, w in enumerate(weights)
                           if (s | bit) >> j & 1) - total for s in allowed}
        limit = sum(max(0, p) for p in profit.values())
        if limit == 0:
            continue
        source, sink = N, N+1
        cap = [{} for _ in range(N+2)]

        def link(x, y, c):
            cap[x][y] = c
            cap[y][x] = 0

        # All interior arcs delete a bit. No reverse arc is an original arc.
        for s, p in profit.items():
            if p > 0:
                link(source, s, p)
            if p < 0:
                link(s, sink, -p)
            for j in range(n):
                if s >> j & 1:
                    assert (s ^ (1 << j)) in profit
                    link(s, s ^ (1 << j), limit+1)

        while True:
            pred = {source: source}
            queue = [source]
            for x in queue:
                for y, rem in cap[x].items():
                    if rem > 0 and y not in pred:
                        queue.append(y)
                        pred[y] = x
                if sink in pred:
                    break
            if sink not in pred:
                break
            y = sink
            delta = limit
            while y != source:
                x = pred[y]
                delta = min(delta, cap[x][y])
                y = x
            y = sink
            while y != source:
                x = pred[y]
                cap[x][y] -= delta
                cap[y][x] += delta
                y = x
        if any(cap[source].values()):
            A = [s | bit for s in allowed if s in pred]
            cut = tuple(2*sum(t >> j & 1 for t in A)-len(A) for j in range(n))
            assert sum(x*w for x, w in zip(cut, weights)) > 0
            return cut
    return None


def find(edges, n):
    cuts = []
    # The templates and cuts only guide search. Every success goes through
    # a separate full check at each possible root.
    for w in vectors(n):
        if any(sum(x*a for x, a in zip(row, w)) > 0 for row in cuts):
            continue
        bad = inequality(edges, w)
        if bad is None:
            assert sum(w) > 0
            return w
        cuts.append(bad)
    return None


def level(k):
    return [x for x in range(64) if x.bit_count() == k]


def renaming(p):
    return tuple(sum(1 << p[i] for i in range(6) if x >> i & 1)
                 for x in range(64))


def overflow():
    """All 3 triples on at most 5 points, or 4 triples on at most 6."""
    tables = [renaming(p) for p in permutations(range(6))]
    seen = set()
    for k in (3, 4):
        for t in combinations(level(3), k):
            if t in seen:
                continue
            if k == 3 and (t[0] | t[1] | t[2]) == 63:
                continue
            for p in tables:
                seen.add(tuple(sorted(p[x] for x in t)))
            yield t


def families():
    """The 6 points other than a failing root, up to relabelling."""
    tables = [renaming(p) for p in permutations(range(6))]
    seen = set()
    for k in range(4):
        for t in combinations(level(3), k):
            if t in seen:
                continue
            if k == 3 and (t[0] | t[1] | t[2]) != 63:
                continue
            aut = []
            for p in tables:
                image = tuple(sorted(p[x] for x in t))
                seen.add(image)
                if image == t:
                    aut.append(p)
            possible = [x for x in level(4)
                        if not any(y & x == y for y in t)]
            done = set()
            for m in range(len(possible)+1):
                for q in combinations(possible, m):
                    if q in done:
                        continue
                    bad = [x for x in level(4) if x not in possible or x in q]
                    five = [x for x in level(5)
                            if all(y in bad for y in level(4) if y & x == y)]
                    if 3*len(bad) + 5*len(five) <= 18:
                        continue
                    for p in aut:
                        done.add(tuple(sorted(p[x] for x in q)))
                    edges = t+q
                    edges += tuple(x for x in level(5)
                                   if not any(y & x == y for y in edges))
                    yield t, q, edges, bad, five


def lifts(t, edges, bad):
    """Enumerate all minimal links through the 7th point leaving >=7 bad fours."""
    possible = [x for x in level(2)+level(3)
                if x not in t and sum(x & v != x for v in bad) >= 7]

    def extend(prefix, start, remaining):
        if len(remaining) < 7:
            return
        seven = edges + tuple(x | 64 for x in prefix)
        seven += tuple(y | 64 for y in level(4)
                       if not any(x & (y | 64) == x for x in seven))
        yield seven
        for k in range(start, len(possible)):
            x = possible[k]
            if any(w & x == w for w in prefix):
                continue
            extendable = [v for v in remaining if x & v != x]
            yield from extend(prefix+(x,), k+1, extendable)

    yield from extend((), 0, bad)


def verify_seven():
    six_types = 0
    overflow_total = 0
    for t in overflow():
        assert find(t, 6) is not None, t
        overflow_total += 1
    print('overflow', overflow_total, flush=True)
    covered = special = total = 0
    for t, q, edges, bad, five in families():
        if len(bad) >= 9:
            # Here we cannot assume the presence of all uncovered fives.
            assert find(t + q, 6) is not None, (t, q)
            six_types += 1
        if find(edges, 6) is not None:
            covered += 1
            continue
        assert not five and len(bad) in (7, 8), (t, q)
        special += 1
        count = 0
        for seven in lifts(t, edges, bad):
            assert find(seven, 7) is not None, (t, q, seven)
            count += 1
        print(t, q, "bad", len(bad), "extensions", count, flush=True)
        total += count
    assert six_types == 610
    print("six without fives", six_types)
    print("six", covered, "special", special, "seven", total)
    assert (overflow_total, covered, special, total) == (25, 777, 5, 44)


@cache
def shadow(n, k, m):
    """A lower bound for the immediate shadow of m distinct k-sets."""
    if not m:
        return 0
    assert 0 < k <= n and 0 < m <= comb(n,k)
    if k == 1:
        return 1
    return min(max(shadow(n-1,k,m-r),r)+shadow(n-1,k-1,r)
               for r in range(max(0,m-comb(n-1,k)),k*m//n+1))


@cache
def triangles(n,e,lower):
    """Triangle upper bound for n vertices, e edges and minimum degree >= lower."""
    assert 0 <= e <= comb(n,2) and 0 <= lower
    if n <= 2:
        return 0
    # Delete one vertex of minimum degree d.
    return max(
        comb(d,2)+triangles(n-1,e-d,max(0,d-1))
        for d in range(max(lower,e-comb(n-1,2)),2*e//n+1)
    )


def score_floor(n, lower):
    """Relax a downset to its ranks subject to the adjacent shadow bounds."""
    cost = {0: 0, 1: n + 1}
    for k in range(1, n + 1):
        next_cost = {}
        for m in range(lower.get(k, 0), comb(n, k) + 1):
            req = shadow(n, k, m)
            possible = [val for size, val in cost.items() if size >= req]
            if possible:
                next_cost[m] = (n + 1 - 2*k)*m + min(possible)
        cost = next_cost
    return min(cost.values())


def full_test():
    verify_seven()
    for n, lower in [(6, {3: 6}), (6, {4: 2}), (7, {4: 7}), (8, {4: 21}),
                     (7, {1: 7, 2: 14, 3: 13}),
                     (9, {1: 9, 2: 36, 3: 44, 4: 32})]:
        cost = score_floor(n, lower)
        print("rank bound", n, lower, cost)
        assert cost >= 2**n
    assert triangles(7, 13, 2) < 13
    bounds = [triangles(8, e, 2) for e in range(8, 20)]
    print("triangle bounds", bounds)
    assert bounds == [3, 5, 5, 6, 8, 11, 11, 12, 14, 17, 21, 22]
    print("PASS independent sets")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    full_test()
