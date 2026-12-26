"""Exact finite checks for the clique substitutions. Run with Python 3.10+.

This script is independent of Lean. It evaluates the full chain in one
direction and checks the resulting polynomial by direct enumeration on
small graphs. Each tuple holds the endpoint increment, arm length and
extra size of the central clique.
"""

from fractions import Fraction
from itertools import product
from math import prod


def chain_sizes(ell, k, extra):
    return [ell + 1] + [1] * (k - 1) + [extra + 1] + [1] * (k - 1) + [ell + 1]


def evaluate(sizes, x):
    """Track contributions ending in an empty or occupied clique."""
    empty, occupied = Fraction(1), Fraction(0)
    for size in sizes:
        empty, occupied = empty + occupied, -x * size * empty
    return empty + occupied


def enumerate_independent(sizes, x):
    """Build the actual graph on individual vertices, then sum over subsets."""
    labels = [i for i, size in enumerate(sizes) for _ in range(size)]
    edges = [(i, j) for j, b in enumerate(labels) for i, a in enumerate(labels[:j])
             if b - a <= 1]
    return sum(prod(-x for bit in bits if bit)
               for bits in product((0, 1), repeat=len(labels))
               if all(not (bits[i] and bits[j]) for i, j in edges))


def check_bracket(ell, k, extra):
    sizes = chain_sizes(ell, k, extra)
    q = Fraction(1, ell + 1)
    centre = q * (1 - q)
    delta = Fraction(2, ell ** (k - 1))
    a, b = centre * (1 - delta), centre * (1 + delta)
    assert sum(sizes) == 2 * ell + 2 * k + 1 + extra
    assert evaluate(sizes, a) > 0
    assert evaluate(sizes, centre) < 0
    assert evaluate(sizes, b) >= 0
    print(f"n={sum(sizes):3}, L={ell:2}, k={k:2}, j={extra}, "
          f"centre={centre}, total bracket width={b - a}")


if __name__ == "__main__":
    for example in [(1, 2, 0), (2, 3, 1)]:
        sizes = chain_sizes(*example)
        for t in [Fraction(0), Fraction(1, 9), Fraction(1, 3), Fraction(2, 5)]:
            assert evaluate(sizes, t) == enumerate_independent(sizes, t)
    for ell, k in [(10, 5), (10, 20), (25, 60)]:
        for extra in [0, 1]:
            check_bracket(ell, k, extra)
