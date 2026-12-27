"""Exact checks for partial response tables, first ambiguity and sharp constants."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def apply(A, x):
    return tuple(dot(row, x) for row in A)


def mat(A, B):
    cols = tuple(zip(*B))
    return tuple(tuple(dot(r, c) for c in cols) for r in A)


def rank(rows):
    pivots = {}
    for row in rows:
        v = list(map(Q, row))
        for j in range(len(v)):
            if not v[j]:
                continue
            if j in pivots:
                v = [b-v[j]*a for a, b in zip(pivots[j], v)]
            else:
                pivots[j] = [a/v[j] for a in v]
                break
    return len(pivots)


def check_orders():
    rng = Random(334)
    tested = 0
    for n in range(1, 7):
        for _ in range(100):
            a, b = rng.randrange(1, 6), rng.randrange(1, 6)

            def matrix(m, k):
                return [tuple(rng.randrange(-2, 3) for _ in range(k)) for _ in range(m)]

            J, K = matrix(n, a), matrix(b, n)
            x, y = matrix(1, n)[0], matrix(1, n)
            T = [matrix(n, n) for _ in range(2)]
            H = mat(K, J)
            G = [mat(mat(K, A), J) for A in T]
            r = rank(H + G[0] + G[1] + mat(y, J))
            c = rank([*zip(*H), *zip(*G[0]), *zip(*G[1]), apply(K, x)])
            order = r + c - rank(H)
            assert r <= rank(J) and c <= rank(K) and order <= n
            if n == order:
                assert r == rank(J) and c == rank(K)
            tested += 1
    return tested


def check_delay():
    for h in range(12):
        # J includes the first h+1 coordinates and K forgets coordinate zero.
        n = h + 2
        J = [[int(i == j) for j in range(n-1)] for i in range(n)]
        K = [[int(i+1 == j) for j in range(n)] for i in range(n-1)]
        assert rank(mat(K, J)) == h
        for extra in (-3, 0, 4):
            T = [[extra if i == 0 or j == n-1 else int(i == j+1)
                  for j in range(n)] for i in range(n)]
            assert mat(mat(K, T), J) == tuple(tuple(int(i == j) for j in range(n-1))
                                                  for i in range(n-1))
            for alpha in (-2, 1, 5):
                x = [alpha]+[0]*(n-1)
                for _ in range(h+1):
                    assert x[-1] == 0
                    x = apply(T, x)
                assert x[-1] == alpha


def evaluate(T, w, x):
    for a in w:
        x = apply(T[a], x)
    return x


def check_transfer():
    rng = Random(64)
    tested = 0
    for n in range(1, 5):
        for _ in range(10):
            # Left uses J = I, right uses K = I, opposite probes are arbitrary.
            def row():
                return tuple(rng.randrange(-2, 3) for _ in range(n))

            def square():
                return tuple(row() for _ in range(n))

            X, Y = [square(), square()], [square(), square()]
            x, y, u, v = row(), row(), row(), row()
            H, G = square(), square()
            trans = [tuple(zip(*b)) for b in Y]
            for length in range(6):
                for word in product(range(2), repeat=length):
                    p = [evaluate(X, word[:i], x) for i in range(length+1)]
                    q = [evaluate(trans, word[i:][::-1], v) for i in range(length+1)]
                    output = dot(y, p[-1]) - dot(q[0], u)
                    total = dot(y, p[-1]) - dot(v, apply(G, p[-1]))
                    total += dot(q[0], apply(H, x)) - dot(q[0], u)
                    for i in range(length+1):
                        total -= dot(q[i], apply(H, p[i])) - dot(q[i], apply(G, p[i]))
                    for i, a in enumerate(word):
                        total += dot(q[i+1], apply(H, apply(X[a], p[i])))
                        total -= dot(q[i+1], apply(Y[a], apply(G, p[i])))
                    assert total == output
                    tested += 1
    return tested


def check_scalar():
    for n in range(32):
        for m in range(1, 16):
            e = Q(1, 2**m)
            difference = 1+e-(1-2*e)**(n+1)
            upper = (2*n+3)*e
            assert upper-2*n*(n+1)*e**2 <= difference <= upper


def check_wire():
    for n in range(40):
        for e in (Q(-1, 3), Q(0), Q(1, 4), Q(3)):
            # J and K are complementary coordinate projections and embeddings.
            p = [(1, (2*j+1)*e) for j in range(n+1)]
            q = [(2*j*e, 1) for j in range(n+1)]

            def direct(v, w):
                return dot((0, v[1]), w) - dot((v[0], 0), w)

            delta = [dot(q[0], (1, e)), (2*n+2)*e - p[n][1]]
            delta.extend(direct(v, w) for v, w in zip(p, q))
            delta.extend(-direct(v, w) for v, w in zip(p, q[1:]))
            assert delta == [e]*(2*n+3)
            assert sum(delta) == (2*n+2)*e - (-e)


def check_entrywise():
    rng = Random(972)
    tested = 0
    for s in (Q(1, 4), Q(1), Q(5, 2)):
        for diff in range(5):
            e = Q(diff, 4)
            for n in range(12):
                limit = (1-(1-e)**(n+2)*(s/(s+e))**(n+1))/s**(n+1)
                assert 1/s**(n+1)-(1-e)**(n+2)/(s+e)**(n+1) == limit
                for _ in range(8):
                    H = s+Q(rng.randrange(6), 4)
                    K = max(s, H+Q(rng.randint(-diff, diff), 4))
                    a = b = 1
                    for _ in range(n+2):
                        u = rng.randrange(5)
                        v = min(4, max(0, u+rng.randint(-diff, diff)))
                        a *= Q(u, 4)
                        b *= Q(v, 4)
                    assert abs(a/H**(n+1)-b/K**(n+1)) <= limit
                    tested += 1
    return tested


if __name__ == "__main__":
    print("dimension inequalities", check_orders())
    check_delay()
    print("first ambiguity checked through rank", 11)
    print("transfer identities", check_transfer())
    check_scalar()
    print("scalar inequalities", 32*15)
    check_wire()
    print("directional equality checks", 40*4)
    print("entrywise inequalities", check_entrywise())
