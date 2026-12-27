"""Small exact checks independent of Lean. Run without Python optimization."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, prod


def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for head in range(total + 1):
        for tail in compositions(total - head, length - 1):
            yield (head,) + tail


def subsets(labels):
    return tuple(
        frozenset(s)
        for k in range(len(labels) + 1)
        for s in combinations(labels, k)
    )


def diagnose(d, law, check_plays=False):
    """Inspect every linked transposition, including every missing set."""
    types = frozenset(range(d))
    sets = subsets(types)
    hit = {s: sum(p for a, p in law.items() if a & s) for s in sets}
    variation = {}
    error = Q(0)
    assert sum(law.values()) == 1
    for i, j in combinations(types, 2):
        offers = [a for a in law if {i, j} <= a]
        if not offers:
            continue
        local = Q(0)
        for other in subsets(types - {i, j}):
            missing = other | {i, j}
            diff = hit[missing - {i}] - hit[missing - {j}]
            if check_plays:
                for offer in offers:
                    vi = two_draws(law, missing, offer, i)
                    vj = two_draws(law, missing, offer, j)
                    assert vi - vj == law[offer] * diff
            local = max(local, abs(diff))
        tv = Q(0)
        for s in sets:
            swapped = s ^ {i, j} if len(s & {i, j}) == 1 else s
            tv += abs(law.get(s, 0) - law.get(swapped, 0)) / Q(2)
        assert local <= tv <= 3 ** (d - 2) * local
        variation[i, j] = tv
        error = max(local, error)
    return error, variation


def two_draws(law, missing, offer, label):
    def pick(a, unseen):
        if a == offer and label in unseen:
            return label
        return min(a & unseen or a)

    value = Q(0)
    for first, p in law.items():
        i = pick(first, missing)
        if i not in missing:
            continue
        remaining = missing - {i}
        for second, q in law.items():
            if pick(second, remaining) in remaining:
                value += p * q
    return value


def values(law, start, deadlines):
    """Min greedy, max greedy and max unrestricted success probabilities.

    Here the list starts one step after the initial state, in forward order.
    """

    @cache
    def go(x, t):
        if t:
            k, r = deadlines[t - 1]
            if sum(min(c, k) for c in x) < r:
                return (0, 0, 0)
        if t == len(deadlines):
            return (1, 1, 1)
        ans = [Q(0), Q(0), Q(0)]
        for a, p in law.items():
            nxt = {i: go(x[:i] + (x[i] + 1,) + x[i + 1:], t + 1) for i in a}
            least = min(x[i] for i in a)
            allowed = [nxt[i] for i in a if x[i] == least]
            ans[0] += p * min(z[0] for z in allowed)
            ans[1] += p * max(z[1] for z in allowed)
            ans[2] += p * max(z[2] for z in nxt.values())
        return tuple(ans)

    return go(start, 0)


def exhaustive():
    d = 3
    menus = subsets(range(d))[1:]
    count = symmetric = hidden = 0
    for weights in compositions(4, len(menus)):
        law = {a: Q(w, 4) for a, w in zip(menus, weights) if w}
        eps, distances = diagnose(d, law, check_plays=True)
        assert (eps == 0) == (not any(distances.values()))
        first_gap = None
        for n in range(1, d + 1):
            lo, hi, best = values(law, (0,) * d, [(1, t + 1) for t in range(n)])
            assert lo <= hi <= best <= lo + comb(n, 2) * eps
            if lo < hi and first_gap is None:
                first_gap = n
        assert (first_gap is None) == (eps == 0)
        for start in product((0, 1), repeat=d):
            lo, _, best = values(law, start, [(0, 0), (1, 2), (2, 4)])
            assert best <= lo + 3 * eps
        count += 1
        symmetric += eps == 0
        hidden += first_gap == d
    print(f"{count} laws, {symmetric} symmetric, {hidden} first distinguished at round {d}")


def alternating(d):
    menus = subsets(range(d))[1:]
    raw = {a: 2**d + 1 + (0 in a) * (-2) ** (len(a) - 1) for a in menus}
    z = sum(raw.values())
    law = {a: Q(w, z) for a, w in raw.items()}
    eps, tv = diagnose(d, law)
    assert eps == Q(1, z) and tv[0, 1] == 3 ** (d - 2) * eps
    print(f"d={d}, error {eps}, variation {tv[0, 1]}")


def shocks(n, delta):
    law = {frozenset({i}): delta for i in range(n)}
    law[frozenset(range(2 * n))] = 1 - n * delta
    eps, _ = diagnose(2 * n, law)
    assert eps == delta
    lo, hi, best = values(law, (0,) * (2 * n), [(1, t + 1) for t in range(n)])
    assert lo == prod(1 - t * delta for t in range(n))
    # Condition on s singletons, all of which must be distinct.
    assert best == hi == sum(
        comb(n, s) * (1 - n * delta) ** (n - s) * delta**s
        * prod(n - j for j in range(s)) for s in range(n + 1)
    )
    c = comb(n, 2)
    assert c * delta - (c * n + c**2) * delta**2 <= best - lo <= c * delta
    print(f"T=N={n}, error {eps}, worst greedy {lo}, optimal {best}, ratio {(best-lo)/eps}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run the checks")
    exhaustive()
    alternating(5)
    shocks(4, Q(1, 100))
