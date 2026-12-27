"""Small independent checks using integer arithmetic and fractions."""

from fractions import Fraction as Q
from itertools import combinations, permutations
from math import factorial


def subsets(sites):
    return [a for k in range(len(sites) + 1) for a in combinations(sites, k)]


def solve(cols, rhs):
    """Solve a square system by row reduction, ignoring dependent bases."""
    n = len(cols)
    mat = [list(map(Q, row)) for row in zip(*cols, rhs)]
    for i in range(n):
        j = next((j for j in range(i, n) if mat[j][i]), None)
        if j is None:
            return None
        mat[i], mat[j] = mat[j], mat[i]
        pivot = mat[i][i]
        mat[i] = [a / pivot for a in mat[i]]
        for j in range(n):
            if j != i and mat[j][i]:
                mat[j] = [a - mat[j][i] * b for a, b in zip(mat[j], mat[i])]
    return [row[-1] for row in mat]


def vertices(m, p):
    traps = subsets(range(m))
    inc = [[1] + [int(j in a) for j in range(m)] for a in traps]
    out = set()
    for basis in combinations(range(len(traps)), m + 1):
        w = solve([inc[k] for k in basis], [1] + [p] * m)
        if w and min(w) >= 0:
            out.add(tuple((traps[k], x) for k, x in zip(basis, w) if x))
    return out


def test_search(n):
    m = n - 1
    p = Q(3, 2 * m)
    value = Q(5, 12)
    laws = vertices(m, p)
    orders = list(permutations(range(n)))
    # Tilt three oriented front pairs by a half atom each.
    weight = dict.fromkeys(orders, 2)
    for i, j in [(0, 1), (1, 2), (2, 0)]:
        tail = tuple(sorted(set(range(n)) - {i, j}))
        weight[(i, j) + tail] -= 1
        weight[(j, i) + tail] += 1
    scale = 2 * factorial(n)
    assert sum(weight.values()) == scale
    assert sum(weight[r] for r in orders if r.index(1) < r.index(0)) == scale // 2 + 1
    for i in range(n):
        other = [j for j in range(n) if j != i]
        assert sum(weight[r] * r.index(i) for r in orders) == scale * m // 2
        for j, k in combinations(other, 2):
            assert 3 * sum(weight[r] for r in orders
                           if max(r.index(j), r.index(k)) < r.index(i)) == scale
        # Evaluate the original first-hit event directly.
        table = {a: Q(sum(weight[r] for r in orders
                          if all(r.index(i) < r.index(other[x]) for x in a)), scale)
                 for a in subsets(range(m))}
        scores = [sum(t * table[a] for a, t in law) for law in laws]
        assert min(scores) == value
        for law in laws:
            success = sum(t / (len(a) + 1) for a, t in law)
            bad = sum(t for a, t in law if len(a) not in (1, 2))
            assert bad <= 12 * (success - value)
    return n * len(laws)


def test_flat(n):
    # Rows record the actual winners of all nonempty races.
    races = subsets(range(n))[1:]
    pivots = {}
    for r in permutations(range(n)):
        row = {}
        for a in races:
            i = min(a, key=r.index)
            if i != a[0]:
                row[(a, i)] = Q(1)
        while row:
            j = min(row)
            if j not in pivots:
                pivots[j] = {b: x / row[j] for b, x in row.items()}
                break
            factor = row[j]
            for k, y in pivots[j].items():
                row[k] = row.get(k, 0) - factor * y
                if not row[k]:
                    del row[k]
    expected = sum(len(a) - 1 for a in races)
    assert len(pivots) == expected
    return expected


if __name__ == "__main__":
    print("Target and extreme-law pairs:", sum(map(test_search, (4, 5))))
    print("Equalizer codimensions for 2 through 6 sites:", list(map(test_flat, range(2, 7))))
