"""Exact finite checks, independent of the Lean proofs."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt
from random import Random


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def ratio(a):
    return max(
        Q(x[i] * y[j], x[j] * y[i])
        for x in a
        for y in a
        for i in range(len(x))
        for j in range(len(y))
    )


def exact(a, b, c):
    """Check tau(c) <= tau(a) tau(b) on max cross ratios, then test equality."""
    x = a * b + 1 - c * (a + b)
    y = 2 * (c - 1)
    assert x >= 0 and x * x >= y * y * a * b
    return x * x == y * y * a * b


def determinant(a):
    (u, v, w), (x, y, z), (p, q, r) = a
    return u * (y * r - q * z) - v * (x * r - p * z) + w * (x * q - p * y)


def check_powers():
    counts = [0, 0, 0]
    for entries in product((1, 3), repeat=9):
        a = [[x*s for x, s in zip(entries[i:i+3], (1, 2, 3))] for i in (0, 3, 6)]
        b = multiply(a, a)
        c = multiply(a, b)
        x, y, z = map(ratio, (a, b, c))
        if x == 1:
            assert y == z == 1
            continue
        square = exact(x, x, y)
        cube = square and exact(x, y, z)
        assert cube == (square and determinant(a) == 0)
        counts[0] += 1
        counts[1] += square
        counts[2] += cube
    assert counts == [498, 44, 8]
    print("nonzero, square equality, cube equality", counts)
    a = [[27, 15, 36], [15, 75, 20], [36, 20, 16]]
    b = multiply(a, a)
    x, y, z = map(ratio, (a, b, multiply(a, b)))
    assert determinant(a) == -57600 and exact(x, x, y) and not exact(x, y, z)
    print("three-state cross ratios", x, y, z)


def check_moments(rng):
    for _ in range(5000):
        z = [rng.randrange(1, 50) for _ in range(rng.randrange(1, 12))]
        x, y = [[Q(rng.randrange(-10, 11), 10) for _ in z] for _ in range(2)]
        t = sum(z)
        u = sum(p * i for p, i in zip(z, x))
        v = sum(p * j for p, j in zip(z, y))
        w = sum(p * i * j for p, i, j in zip(z, x, y))
        a, b = (Q(rng.randrange(1, 100), 100) for _ in range(2))
        c = a * b
        loss = ((1 + c)**2 * ((t - c*w)**2 - (a*u - b*v)**2)
                - (1 - c)**2 * ((t + c*w)**2 - (a*u + b*v)**2))
        score = 2*t*(t-w) + (u+v)**2
        assert c*(1-a*a)*(1-b*b)*score <= loss <= 4*c*score
        assert (loss == 0) == (w == t and u == v == 0)
    print("moment checks", 5000)


def root(n):
    r = isqrt(n)
    assert r*r == n
    return r


def edge(a, rows, cols):
    i, j = rows
    k, l = cols
    x = root(a[i][k]*a[j][l])
    y = root(a[i][l]*a[j][k])
    return Q(abs(x-y), x+y)


def check_diagonals(rng):
    sizes = [2, 3, 4, 3, 2]
    matrices = [[[rng.randrange(1, 12)**2 for _ in range(n)] for _ in range(m)]
                for m, n in zip(sizes, sizes[1:])]
    states = [list(combinations(range(n), 2)) for n in sizes]

    def value(path):
        val = Q(1)
        for a, r, s in zip(matrices, path, path[1:]):
            val *= edge(a, r, s)
        return val

    best, path = max((value(path), path) for path in product(*states))
    steps = [Q(0)] * len(states[0])
    steps[0] = Q(1)
    for a, r, s in zip(matrices, states, states[1:]):
        steps = [max(v * edge(a, i, j) for i, v in zip(r, steps)) for j in s]
    assert best == steps[0]
    budget = Q(1)
    for a, r, s in zip(matrices, states, states[1:]):
        budget *= max(edge(a, i, j) for i in r for j in s)
    assert best == Q(191807, 682760) < budget == Q(168861, 425048)
    gates = []
    for h in range(1, len(matrices)):
        a, b = matrices[h-1:h+1]
        i, j = path[h-1]
        k, l = path[h+1]
        d = [Q(0)] * sizes[h]
        for t in path[h]:
            d[t] = Q(1, root(a[i][t]*a[j][t]*b[t][k]*b[t][l]))
        gates.append(d)

    def evaluate(ds):
        out = matrices[0]
        for d, b in zip(ds, matrices[1:]):
            out = multiply([[x*y for x, y in zip(row, d)] for row in out], b)
        return ratio(out)

    target = ((1+best)/(1-best))**2
    assert evaluate(gates) == target
    for _ in range(200):
        d = [[rng.randrange(1, 24) for _ in range(n)] for n in sizes[1:-1]]
        assert evaluate(d) <= target
    print("four-factor optimum, product bound, indices", best, budget, path)


if __name__ == "__main__":
    random = Random(81351)
    check_powers()
    check_moments(random)
    check_diagonals(Random(0))
