"""Exhaustive design checks over rational data. Uses only the standard library."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from finite import equilibrium, solve


def subsets(n):
    return [frozenset(s) for k in range(n + 1) for s in combinations(range(n), k)]


def check(rng, n):
    I, choices = range(n), subsets(n)
    K = [[F(rng.randrange(5), 5 * n) for j in I] for i in I]
    a, d, W = [[F(rng.randint(0, 8), 3) for _ in I] for _ in range(3)]
    z = [F(0)] * n
    t = rng.randrange(n)
    radius = lambda S: [min(a[i], d[i]) if i in S else a[i] for i in I]
    direct = {S: equilibrium(K, radius(S), z, W)[t] for S in choices}
    for S, T in product(choices, repeat=2):
        assert direct[S | T] + direct[S & T] <= direct[S] + direct[T]
        if S <= T:
            assert direct[S] >= direct[T]
    priced = {}
    for A in choices:
        M = [[F(i == j) - (K[i][j] if i not in A else 0) for j in I] for i in I]
        base = solve(M, [W[i] if i in A else a[i] for i in I])[t]
        green = [solve(M, [F(i == j and i not in A) for i in I])[t] for j in I]
        p = [green[i] * (a[i] - min(a[i], d[i])) for i in I]
        assert min(p) >= 0
        priced[A] = base, p
        for S in choices:
            assert direct[S] <= base - sum(p[i] for i in S)
    for k in range(n + 2):
        opt = min(direct[S] for S in choices if len(S) <= k)
        lower, upper = [], []
        for base, p in priced.values():
            lower.append(max(base - k * b - sum(max(q - b, 0) for q in p) for b in p + [F(0)]))
            upper.append(base - sum(sorted(p, reverse=True)[:k]))
        assert lower == upper and min(lower) == opt
    for S in choices:
        tight = [(base, p) for base, p in priced.values() if base - sum(p[i] for i in S) == direct[S]]
        assert tight
        if direct[S] == min(direct[T] for T in choices if len(T) <= len(S)):
            assert all(p[i] >= p[j] for _, p in tight for i in S for j in I if j not in S)


if __name__ == "__main__":
    rng = Random(352)
    for j in range(100):
        check(rng, 1 + j % 4)
    print("100 design instances passed, including empty and oversized budgets")
