"""Small independent checks of change masks, intersections and sharp examples."""
from itertools import permutations, product
from random import Random


def inv(p):
    return tuple(p.index(i) for i in range(len(p)))


def stable(A, B, p):
    q = inv(p)
    return all(A[i][p[i]] <= A[i][j] or B[j][q[j]] <= B[j][i]
               for i, j in product(range(len(p)), repeat=2))


def movement(A, C, i, j):
    return any((A[i][k] < A[i][j]) != (C[i][k] < C[i][j]) for k in range(len(A)))


def mask(A, B, C, D):
    return {(i, j) for i, j in product(range(len(A)), repeat=2)
            if movement(A, C, i, j) and movement(B, D, j, i)}


def cycle(n, S):
    # DFS, independent of the permutation characterization
    def walk(x, prev, path):
        if x in path:
            return True
        nbr = [n+j for i, j in S if i == x] if x < n else [i for i, j in S if n+j == x]
        return any(walk(y, x, path | {x}) for y in nbr if y != prev)
    return any(walk(x, None, set()) for x in range(n))


def probe(rng, n, trials):
    perms = list(permutations(range(n)))
    checked = broken = 0
    for _ in range(trials):
        A, B, C, D = [[rng.choice(perms) for _ in range(n)] for _ in range(4)]
        X = [p for p in perms if stable(A, B, p)]
        Y = [p for p in perms if stable(C, D, p)]
        S = mask(A, B, C, D)
        for p, q in product(X, repeat=2):
            if p >= q:
                continue
            # Membership of doubled midpoint in the second Rothblum system
            def mass(i, j):
                return (p[i] == j) + (q[i] == j)
            if any(sum(mass(i, k) for k in range(n) if C[i][k] <= C[i][j]) +
                   sum(mass(k, j) for k in range(n) if D[j][k] < D[j][i]) < 2
                   for i, j in product(range(n), repeat=2)):
                continue
            checked += 1
            if not cycle(n, S):
                assert p in Y and q in Y
                assert all((A[i][u] < A[i][v]) == (C[i][u] < C[i][v])
                           for i, (u, v) in enumerate(zip(p, q)))
            if not any(all(r[i] in (p[i], q[i]) for i in range(n)) for r in set(X) & set(Y)):
                broken += 1
                assert cycle(n, S)
    return checked, broken


def sharp(p, q, a, b):
    n = len(p)
    q2 = list(q)
    q2[a], q2[b] = q2[b], q2[a]
    i = next(k for k in range(n) if p[k] != q[k])
    left, right = {(i, p[a]), (a, p[i])}, {(p[a], i), (p[i], a)}
    def order(u, v, cross):
        return [[0 if u[k] == j else 2 if v[k] == j else 1 if (k, j) in cross else j + 3
                 for j in range(n)] for k in range(n)]
    t = list(p)
    t[a], t[b] = t[b], t[a]
    A, B = order(p, q2, left), order(inv(q2), inv(p), right)
    C, D = order(q, t, left), order(inv(t), inv(q), right)
    assert stable(A, B, p) and stable(A, B, q2)
    assert stable(C, D, q) and stable(C, D, t)
    assert mask(A, B, C, D) == {(k, x) for k in range(n) if p[k] != q[k] for x in (p[k], q[k])}
    for r in product(*(set(x) for x in zip(p, q2))):
        if len(set(r)) == n:
            assert not (stable(A, B, r) and stable(C, D, r))


if __name__ == "__main__":
    rng = Random(510)
    print("Common midpoints and support obstructions", probe(rng, 3, 12000))
    count = 0
    for n in range(4, 9):
        p = tuple(rng.sample(range(n), n))
        for q in permutations(p[2:]):
            if q != p[2:]:
                sharp(p, p[:2] + q, 0, 1)
                count += 1
    print("Sharp constructions", count)
    # Check the graph interpretation of Forest by all subgraphs of K(3,3).
    edges = list(product(range(3), repeat=2))
    for bits in product((0, 1), repeat=9):
        S = {e for e, b in zip(edges, bits) if b}
        exists = any(p != q and all((i, j) in S for i in range(3) if p[i] != q[i]
                                     for j in (p[i], q[i]))
                     for p in permutations(range(3)) for q in permutations(range(3)))
        assert cycle(3, S) == exists
    print("Masks checked", 2**9)
    # Enumerate actual integral stable sets of both cyclic profiles.
    for n in range(2, 9):
        a = list(range(n))
        b = [1, 0] + a[2:]
        def family(labels):
            A = [[(j-labels[i]) % n for j in a] for i in a]
            B = [[-A[i][j] for i in a] for j in a]
            return {p for p in permutations(a) if stable(A, B, p)}
        X, Y = family(a), family(b)
        assert len(X) == n == len(Y)
        assert len(X & Y) == (2 if n == 2 else 0)
        print("Size, stable per instance, common", n, n, len(X & Y))
