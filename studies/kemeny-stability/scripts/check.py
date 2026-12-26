"""Exact finite checks for Kemeny stability, independent of the Lean proofs.

Use only integer principal minors and explicit tours. No proof depends on
this script or its output. Run with Python 3.10 or later, without -O.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

Row = tuple[int, ...]
Matrix = tuple[Row, ...]
Tour = tuple[int, ...]
Support = tuple[frozenset[int], ...]


def minor(a: Matrix, rows: Row, cols: Row) -> int:
    """Laplace expansion, including the empty determinant in dimension two."""
    if not rows:
        return 1
    return sum(
        (-1) ** k * a[rows[0]][j] * minor(a, rows[1:], cols[:k] + cols[k + 1 :])
        for k, j in enumerate(cols)
    )


def excess(a: Matrix, m: int) -> Fraction | None:
    """For P = a/m, use L = mI - a. Return None for reducible P."""
    n = len(a)
    v = range(n)
    lap = tuple(tuple(m * (i == j) - a[i][j] for j in v) for i in v)
    # Every root needs a positive tree minor for strong connectivity.
    trees = [minor(lap, s, s) for s in combinations(v, n - 1)]
    if min(trees) == 0:
        return None
    assert min(trees) > 0
    forests = sum(minor(lap, s, s) for s in combinations(v, n - 2))
    # Degrees n-1 and n-2 in the entries of L account for the factor m.
    return Fraction(2 * m * forests, sum(trees)) - (n - 1)


def tours(n: int) -> list[Tour]:
    result = []
    for tail in permutations(range(1, n)):
        order = (0,) + tail
        successor = dict(zip(order, order[1:] + (0,)))
        result.append(tuple(successor[i] for i in range(n)))
    return result


def twin_support(f: Tour, i: int) -> Support:
    rows = [frozenset([j]) for j in f]
    rows[i] = frozenset([f[i], f[f[i]]])
    rows[f[i]] = rows[f[f[i]]]
    return tuple(rows)


def check(n: int, m: int) -> Counter:
    v = range(n)
    rows = [r for r in product(range(m + 1), repeat=n) if sum(r) == m]
    cycles = tours(n)
    twins = {twin_support(f, i) for f in cycles for i in v} if n >= 3 else set()
    counts = Counter()

    for a in product(rows, repeat=n):
        x = excess(a, m)
        if x is None:
            continue
        counts["irreducible"] += 1
        assert x >= 0, a
        support = tuple(frozenset(j for j in v if r[j]) for r in a)
        positive = [f for f in cycles if all(f[i] in support[i] for i in v)]
        endpoint = x == 1 and not positive
        assert endpoint == (support in twins), a
        if endpoint:
            counts["endpoint"] += 1
        if x >= 1:
            continue

        counts["subcritical"] += 1
        assert positive, a
        radius = n * x / (n - 1 + x)
        bound = n * x / ((n - 1) * (1 - x))
        tv = {f: max(Fraction(m - a[i][f[i]], m) for i in v) for f in positive}
        odds = {
            f: sum(Fraction(m - a[i][f[i]], a[i][f[i]]) for i in v)
            for f in positive
        }
        assert any(tv[f] <= radius and odds[f] <= bound for f in positive), a
        if (2 * n - 1) * x < n - 1:
            assert sum(2 * t < 1 for t in tv.values()) == 1, a

        # A bypass may randomize a single row, with just the next two targets.
        bypass = any(
            all(support[k] == {f[k]} for k in v if k != i)
            and support[i] <= {f[i], f[f[i]]}
            for f in positive for i in v
        )
        triangle = (
            n == 3 and len(positive) == 2 and all(a[i][i] == 0 for i in v)
            and len(set(odds.values())) == 1
        )
        assert (min(tv.values()) == radius) == bypass, a
        assert (min(odds.values()) == bound) == (bypass or triangle), a
        if bypass or triangle:
            counts["tight"] += 1
        if triangle:
            counts["triangle"] += 1
            assert 3 * x >= 2, a
            assert (3 * x == 2) == all(2 * a[i][j] == m for i in v for j in v if i != j), a
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact checks.")
    fields = "irreducible subcritical tight triangle endpoint".split()
    print("n denominator", *fields)
    totals = Counter()
    for n, m in [(2, 12), (3, 6), (4, 2)]:
        counts = check(n, m)
        print(n, m, *(counts[key] for key in fields))
        totals.update(counts)
    print("total -", *(totals[key] for key in fields))
