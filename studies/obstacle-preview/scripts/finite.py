"""Exact tests on cyclic and acyclic directed examples, independent of Lean."""
from fractions import Fraction as F
from itertools import product
from random import Random


def solve(A, b):
    rows = [row + [v] for row, v in zip(A, b)]
    for i, row in enumerate(rows):
        pivot = row[i]
        assert pivot
        row[:] = [x / pivot for x in row]
        for j, other in enumerate(rows):
            if j != i:
                other[:] = [x - other[i] * y for x, y in zip(other, row)]
    return [row[-1] for row in rows]


def equilibrium(K, f, l, u):
    I = range(len(f))
    for active in product([0, -1, 1], repeat=len(f)):
        A = [[F(i == j) - (K[i][j] if not active[i] else 0) for j in I] for i in I]
        x = solve(A, [{-1: l[i], 0: f[i], 1: u[i]}[active[i]] for i in I])
        if all(x[i] == min(u[i], max(l[i], f[i] + sum(K[i][j] * x[j] for j in I))) for i in I):
            return x
    raise AssertionError("no solution")


def add(x, y):
    return [a + b for a, b in zip(x, y)]


def sub(x, y):
    return [a - b for a, b in zip(x, y)]


def le(x, y):
    return all(a <= b for a, b in zip(x, y))


def test(rng, n):
    I = range(n)
    K = [[F(rng.randrange(5), 5 * n) for j in I] for i in I]
    z = [F(0) for i in I]
    vec = lambda a, b: [F(rng.randint(a, b), 3) for i in I]
    w, l, f, d = vec(0, 7), vec(-6, 1), vec(-8, 8), vec(-5, 5)
    T = lambda v: equilibrium(K, v, z, w)
    S = lambda v: equilibrium(K, v, l, add(l, w))
    anchor = sub(l, [sum(a * b for a, b in zip(row, l)) for row in K])
    assert le(sub(S(add(f, d)), S(f)), T(d))
    assert sub(S(add(anchor, d)), S(anchor)) == T(d)
    a, h, b = vec(0, 5), vec(0, 4), vec(0, 4)
    g = add(a, b)
    assert le(sub(T(add(g, h)), T(g)), sub(T(add(a, h)), T(a)))
    B = lambda v: equilibrium(K, v, sub(z, w), w)
    assert B(sub(z, a)) == sub(z, T(a))
    assert le(sub(B(add(f, a)), B(sub(f, a))), add(T(a), T(a)))


if __name__ == "__main__":
    rng = Random(712)
    for i in range(240):
        test(rng, 1 + i % 3)
    print("240 exact rational systems passed")
