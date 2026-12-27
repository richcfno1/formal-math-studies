"""Independent finite checks for the ancillary-size game. No Lean dependencies."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def risk(n, theta, delta):
    p = (1 + theta) / 2
    return sum(comb(n, k) * p ** k * (1 - p) ** (n - k) * (delta(k) - theta) ** 2
               for k in range(n + 1))


def candidate(n, theta):
    if n <= 3:
        return risk(n, theta, lambda k: (2 * k - n) / (n + F(5, 4)))
    b = {4: F(1, 3), 5: F(2, 5)}[n]
    return risk(n, theta, lambda k: (1 - b) * (2 * k - n) / n)


def coordinates(n):
    return [F((n - 2) * (n - 3), 2), -(n - 1) * (n - 3), F((n - 1) * (n - 2), 2)]


def interp(y, n):
    return sum(w * v for w, v in zip(coordinates(n), y))


def cap_ok(n, a):
    p = interp([i / (a + i) ** 2 for i in [1, 2, 3]], n)
    q = interp([a ** 2 / (a + i) ** 2 for i in [1, 2, 3]], n)
    return p >= 0 and q >= 0 and (n*p + q >= 1 or (1 - n*p - q)**2 <= 4*n*p*q)


def laws(support):
    # Extreme laws for fixed zeroth, first and second moments.
    m, s = F(3881, 2120), F(7981, 2120)
    for u in combinations(support, 3):
        w = []
        for i, j, k in [u, u[1:] + u[:1], u[2:] + u[:2]]:
            w.append((s - (j+k)*m + j*k) / ((i-j)*(i-k)))
        if min(w) < 0:
            continue
        assert sum(w) == 1 and sum(i*x for i, x in zip(u, w)) == m
        assert sum(i*i*x for i, x in zip(u, w)) == s
        yield u, w


def main():
    tests = 0
    for i in range(-40, 41):
        t = F(i, 40)
        values = {n: candidate(n, t) for n in range(1, 6)}
        for u, w in laws(range(1, 6)):
            mixed = sum(x * values[n] for x, n in zip(w, u))
            assert mixed <= F(10, 53)
            assert (mixed == F(10, 53)) == (u == (1, 2, 3))
            tests += 1
    print("Five-size extreme-law risk checks:", tests)
    p, q = [interp([candidate(n, F(i)) for n in (1, 2, 3)], 6) for i in (0, 1)]
    assert min(p, q) > 0 and 12*p + q < F(12, 18)
    print("Size-six dual obstruction:", p, q, 12*p + q, "<", F(2, 3))
    tests = 0
    for i, n in product(range(100, 174), range(4, 60)):
        a = F(i, 100)
        if cap_ok(n + 1, a):
            assert cap_ok(n, a)
        tests += 1
    print("Downward closure tests:", tests)


if __name__ == "__main__":
    main()
