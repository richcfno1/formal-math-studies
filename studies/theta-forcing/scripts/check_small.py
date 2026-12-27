"""Finite sanity checks, independent of Lean. Run with python -B.

Entries of A are twice the host weights. All polynomial checks use exact
arithmetic. Only logarithmic comparisons use floats (absolute tolerance 1e-11).
"""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import fsum, log

V = range(3)
PAIRS = list(product(V, repeat=2))
SUBSETS = [tuple(i for i in V if mask >> i & 1) for mask in range(8)]
TOL = 1e-11


def hosts():
    for values in product(range(3), repeat=6):
        a = [[0] * 3 for _ in V]
        for (x, y), value in zip(combinations_with_replacement(V, 2), values):
            a[x][y] = a[y][x] = value
        yield a


def multiply(a, b):
    vertices = range(len(a))
    return [[sum(a[x][z] * b[z][y] for z in vertices) for y in vertices]
            for x in vertices]


def densities(a):
    # All maps from the seven labelled vertices of Theta(2,2,4).
    raw = sum(a[x][u] * a[u][y] * a[x][v] * a[v][y] *
              a[x][r] * a[r][z] * a[z][s] * a[s][y]
              for x, y, u, v, r, z, s in product(V, repeat=7))
    b = multiply(a, a)
    d = multiply(b, b)
    assert raw == sum(b[x][y] ** 2 * d[x][y] for x, y in PAIRS), a

    # Two copies of a three-arm tree with arm lengths 1,1,2.
    # Share all three leaves, then forget the leaf on the long arm.
    marked = [[sum(a[x][u] * a[x][v] * b[x][z] for x in V) for z in V]
              for u, v in PAIRS]
    assert raw == sum(k ** 2 for row in marked for k in row), a
    theta = Q(raw, 3**7 * 2**8)
    unmarked = Q(sum(sum(row) ** 2 for row in marked), 3**8 * 2**8)
    assert unmarked <= theta, a
    return theta, unmarked


def entropy(a, rows, total):
    # Start from the stationary distribution and take two transition steps.
    # Isolated vertices have stationary mass zero.
    joint = [sum(Q(a[x][z] * a[z][y], total * rows[z]) for z in V if rows[z])
             for x, y in PAIRS]
    assert sum(joint) == 1, a
    marginal_kl = fsum(r / total * log(3 * r / total) for r in rows if r)
    joint_kl = fsum(q * log(9 * q) for q in joint if q)
    return 6 * marginal_kl + joint_kl


def check_rigidity(a, degree):
    rectangular = all(a[x][v] for x, u, y, v in product(V, repeat=4)
                      if a[x][u] and a[y][u] and a[y][v])
    one_level = len({w for row in a for w in row if w}) == 1
    expected = rectangular and one_level
    power = a
    for n in range(2, 6):
        power = multiply(power, a)
        q = [Q(3 * power[x][y], degree**n) for x, y in PAIRS]
        assert sum(q) == 9 and (len(set(q) - {0}) == 1) == expected, a
        kl = fsum(v * log(v) for v in q if v) / 9
        for r in (2, 3, 4):
            gap = log(sum(v**r for v in q) / 9) - (r - 1) * kl
            assert gap >= -TOL and (abs(gap) <= TOL) == expected, (a, n, r)
    return expected


def main():
    if not __debug__:
        raise RuntimeError("Run without Python optimization so assertions are active")
    isolated = regular = tight = cuts = 0
    for a in hosts():
        rows = list(map(sum, a))
        total = sum(rows)
        p = Q(total, 18)
        theta, unmarked = densities(a)
        assert p**8 <= unmarked, a
        isolated += 0 in rows
        if not total:
            continue
        assert entropy(a, rows, total) <= log(unmarked / p**8) + TOL, a
        is_regular = len(set(rows)) == 1
        if is_regular:
            regular += 1
            tight += check_rigidity(a, rows[0])
        log_gap = log(theta / p**8)
        for s, t in product(SUBSETS, repeat=2):
            mass = sum(a[x][y] for x in s for y in t)
            cut = abs(Q(mass, 18) - p * Q(len(s) * len(t), 9))
            for g in (2, 3):  # Both possible pair sums of half-lengths.
                assert (cut / p)**(2*g) <= 4**g * log_gap + TOL, (a, s, t)
            if is_regular:
                z = 4 * cut
                assert p**4 * z**4 + 2 * p**2 * z**6 <= theta - p**8, (a, s, t)
            cuts += 1

    # Equal blocks on two vertices attain the sharp coefficient for Theta(2,2,2).
    for d in (4, 8, 16):
        p, e = Q(1, 2), Q(1, d)
        w = [[p + e, p - e], [p - e, p + e]]
        t = sum((v / 2)**3 for row in multiply(w, w) for v in row) / 4
        cut = (w[0][0] - p) / 4
        assert t - p**6 == 3 * p**2 * (4 * cut)**4
    assert cuts == 728 * 64
    print(f"729 hosts ({isolated} with isolates), {cuts} positive-density cut tests")
    print(f"{regular} positive regular hosts, {tight} entropy equality cases")
    print("Three two-block sharpness checks passed")


if __name__ == "__main__":
    main()
