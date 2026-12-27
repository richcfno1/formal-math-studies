"""Exhaustive independent binary tests for constrained commutators."""
from itertools import product


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def combine(v, rows):
    z = 0
    while v:
        x = v & -v
        z ^= rows[x.bit_length() - 1]
        v ^= x
    return z


def bracket(a, b):
    return tuple(combine(x, b) ^ combine(y, a) for x, y in zip(a, b))


def triangular(diag):
    n = len(diag)
    return list(product(*(range(diag[i] << i, 1 << n, 2 << i) for i in range(n))))


def square_tests():
    count = 0
    for n in range(5):
        cases = {d: triangular(d) for d in product(range(2), repeat=n)}
        targets = triangular((0,) * n)
        for x, y in product(cases, repeat=2):
            outputs = {bracket(a, b) for a in cases[x] for b in cases[y]}
            assert (len(outputs) == len(targets)) == (len(set(zip(x, y))) == n)
            count += 1
    return count


def check(a, b, p, q):
    n = len(a)
    z = bracket(a, b)
    d = a + b
    e = tuple((u << n) | v for u, v in zip(a, b))
    assert rank(d) == rank(e) == n
    possible = {}
    # Rows of L have pinned first n columns. Put the p free columns on the right.
    for free in product(range(1 << p), repeat=2*n):
        left = tuple((x << p) | y for x, y in zip(d, free))
        ell = rank(left)
        for rows in product(range(1 << (2*n)), repeat=q):
            right = e + rows
            target = tuple(combine(x, left) for x in right)
            possible.setdefault(target, set()).add((ell, rank(right)))
    count = 0
    for t in product(range(1 << p), repeat=n):
        top = tuple((x << p) | y for x, y in zip(z, t))
        for bottom in product(range(1 << (n+p)), repeat=q):
            target = top + bottom
            a0, b0, m = rank(top), rank([x >> p for x in target]), rank(target)
            assert (target in possible) == (m <= a0+b0)
            predicted = {(i,j) for i in range(m+n-b0, n+p+1)
                         for j in range(m+n-a0, n+q+1) if i+j <= 2*n+m}
            assert predicted == possible.get(target,set()), (a,b,p,q,target,predicted)
            count += 1
    return count


if __name__ == "__main__":
    print(f"Diagonal pairs tested: {square_tests()}")
    cores = [((1,), (1,)), ((1, 2), (0, 0)), ((1, 0), (2, 2)),
             ((1, 2), (3, 2)), ((3, 0), (0, 2))]
    cases = sum(check(a, b, p, q) for a,b in cores for p,q in product(range(3), repeat=2))
    print(f"Border targets and admissible rank spectra tested: {cases}")
