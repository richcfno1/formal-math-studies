"""Independent integer checks. Only the standard library is required."""

from itertools import permutations, product
from random import Random


def cells(N):
    return [(i, j) for j in range(N) for i in range(j + 1)]


def outcome(pool, a, b, others, i, j, reverse):
    stock = set(pool)
    order = list(others)
    order.insert(i, int(reverse))
    order.insert(j + 1, int(not reverse))
    picks = [None, None]
    for actor in order:
        rank = (a, b)[actor] if isinstance(actor, int) else actor
        item = next((x for x in rank if x in stock), None)
        if item is not None:
            stock.remove(item)
        if isinstance(actor, int):
            picks[actor] = item
    return picks


def exact(cells, weights, n, d, k, p):
    return sum(
        ab * (d * (i < k and j < p) - n * (i < p))
        + ba * (d * (i < p) - n * (j < k))
        for (i, j), (ab, ba) in zip(cells, weights)
    )


def check_scripts():
    count = 0
    for N in range(1, 10):
        for p in range(1, N + 2):
            for k in range(p):
                a = tuple(range(k + 1))
                b = (k,)
                others = [b if t + 1 == p else a[:-1] for t in range(N - 1)]
                for i, j in cells(N):
                    for rev in (False, True):
                        x, y = outcome(a, a, b, others, i, j, rev)
                        got = x is not None, y is not None
                        want = (j < k, i < p) if rev else (i < p, i < k and j < p)
                        assert got == want
                        count += 1
    print(count, "script outcomes")


def check_rankings():
    # With four goods, relabel to make A's strict ranking the identity.
    # Every binary utility consistent with that order is a prefix.
    N = 3
    a = tuple(range(4))
    rng = Random(941)
    slots = cells(N)
    cases = []
    for n, d in ((0, 1), (1, 1), (7, 5), (2, 1)):
        w = [(rng.randrange(11), rng.randrange(11)) for _ in slots]
        best = max([0] + [exact(slots, w, n, d, k, p)
                            for p in range(1, N+2) for k in range(p)])
        cases.append((w, n, d, best))
    count = 0
    for b, c, e in product(permutations(a), repeat=3):
        picks = [outcome(a, a, b, [c, e], i, j, rev)
                 for i, j in slots for rev in (False, True)]
        for h in range(5):
            for w, n, d, bound in cases:
                total = sum(w[t//2][t % 2] * (d * (y < h) - n * (x < h))
                            for t, (x, y) in enumerate(picks))
                assert total <= bound
                count += 1
    print(count, "four-agent inequalities")


def check_frontier():
    count = 0
    for N in range(1, 24):
        slots = cells(N)
        flat = [(1, 1)] * len(slots)
        for n, d in ((1, 1), (6, 5), (7, 5), (17, 12), (2, 1)):
            all_tests = [
                exact(slots, flat, n, d, k, p)
                for p in range(1, N + 2) for k in range(p)
            ]
            front = [2*d*k*(N-k) - (n-d)*(N*(N+1)+k*(k+1)) for k in range(N + 1)]
            assert 2 * max(0, *all_tests) == max(0, *front)
            for k, val in enumerate(front):
                peak = ((k == 0 or (n+d)*(2*k-1) <= 2*d*N-(n-d))
                        and (k == N or (n+d)*(2*k+1) >= 2*d*N-(n-d)))
                assert peak == (val == max(front))
            count += len(all_tests)
    print(count, "uniform tests")


if __name__ == "__main__":
    check_scripts()
    check_rankings()
    check_frontier()
