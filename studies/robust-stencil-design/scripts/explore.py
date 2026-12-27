"""Brute force small jitter grids, plus exact checks of the midpoint penalty."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def cost(x, k):
    return sum(
        sum(prod(t) for t in combinations(x[:i]+x[i+1:], len(x)-1-k)) /
        prod(abs(x[i]-z) for j, z in enumerate(x) if j != i)
        for i in range(len(x))
    )


def peak(x, k, grid):
    trials = [(cost(tuple(m*y for m, y in zip(ms, x)), k), ms)
              for ms in product(grid, repeat=len(x))]
    worst = max(v for v, _ in trials)
    corners = {grid[0], grid[-1]}
    assert all(set(ms) <= corners for v, ms in trials if v == worst)
    assert all(ms[0] == grid[-1] and ms[-1] == grid[0] for v, ms in trials if v == worst)
    return worst


if __name__ == "__main__":
    q = F(9, 10)
    a = [F(i, 10) for i in [3, 4, 7, 9]]
    b = [F(i, 10) for i in [3, 5, 6, 10]]
    for n in range(2, 5):
        x = tuple(i*i for i in a[:n])
        y = tuple(i*i for i in b[:n])
        z = tuple(i*j for i, j in zip(a[:n], b[:n]))
        for k in range(n):
            u, v, w = [peak(t, k, [q, (q+1)/2, F(1)]) for t in (x, y, z)]
            margin = (u+v)/2 - w
            penalty = (q*q*x[0])**2 * max((i-j)**2 for i, j in zip(x, y))/8
            assert margin >= penalty > 0
            print(n, k, "midpoint margin", float(margin), "guarantee", float(penalty))

    # Two widely separated close pairs. Test the one-transition hypothesis.
    x = [F(i, 100) for i in [8, 9, 80, 89]]
    for k in range(4):
        results = {m: cost(tuple(t*s for t, s in zip(m, x)), k)
                   for m in product([F(1), q], repeat=4)}
        best = max(results.values())
        assert [m for m, v in results.items() if v == best] == [(1, q, 1, q)]
        print("two pairs", k, "maximum =", best, "at (1, q, 1, q)")
