"""Exact finite-grid tests for the obstruction. No data enter the Lean proof."""

from fractions import Fraction as Q
from itertools import product


def score(x, n, e):
    m = sum(x)
    if m == 0:
        return 0
    if m == 3*n:
        return 1
    if 2*m == 3*n:
        return Q(1, 2)
    return e if 2*m < 3*n else 1-e


def worst(n, f):
    grid = list(product(range(n+1), repeat=3))
    values = {x: f(x) for x in grid}
    for x in grid:
        assert values[x] + values[tuple(n-i for i in x)] == 1
    errors = (abs(values[tuple(min(n, i+j) for i, j in zip(x, y))] - min(1, u+v))
              for x, u in values.items() for y, v in values.items())
    return max(errors)


if __name__ == "__main__":
    for n in (1, 2, 3, 4, 6):
        for e in (Q(0), Q(1, 8), Q(1, 5), Q(1, 4)):
            defect = worst(n, lambda x: score(x, n, e))
            print("denominator", n, "Boolean error", e, "addition defect", defect)
            assert defect == 1-3*e
    # The weighted median and sum have the correct Boolean outputs but fail on ties.
    assert worst(2, lambda x: Q(sum(x)+sorted(x)[1], 8)) == Q(3, 8)
