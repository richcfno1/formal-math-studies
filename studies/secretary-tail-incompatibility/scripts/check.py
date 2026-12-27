"""Independent exact checks by categorical outcomes and explicit permutations."""

from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from math import prod


@cache
def wins(outcome):
    orders = list(permutations(range(len(outcome))))
    mid = top = 0
    for order in orders:
        winner = next(outcome[i] for i in order if outcome[i])
        mid += winner >= 2
        top += winner == 3
    return mid, top, len(orders)


def share(h, m, b):
    # Rows give the direct categorical probabilities, in order
    # inactive, low, middle, high.
    rows = [(p * r * t, p * r * (1 - t), p * (1 - r), 1 - p)
            for p, r, t in zip(h, m, b)]
    n = len(rows)
    middle = top = Q(0)
    for outcome in product(range(4), repeat=n):
        if not any(outcome):
            continue
        mass = prod(row[i] for row, i in zip(rows, outcome))
        if mass:
            k, t, count = wins(outcome)
            middle += mass * k / count
            top += mass * t / count
    return middle, top


def flat(n, root):
    return sum(root ** j for j in range(n + 1)) / (n + 1)


def test(h, m, b, r, s):
    n = len(h) - 1
    high, medium, low = map(prod, (h, m, b))
    assert low == r ** n and medium * low == s ** n
    p, t = share(h, m, b)
    d = p - (1 - high * medium) * flat(n, r)
    e = t - (1 - high) * flat(n, s)
    assert d >= 0 and e >= 0
    for a, z in [(1, 1), (3, 1), (1, 5)]:
        cost = min(a * low * (1-low) / 6, z * low * medium / 2)
        assert a * d + z * e >= (1-high) * (1-medium) * cost

    if 0 < low < 1 and high * medium < 1:
        f = [x*y for x, y in zip(h, m)]
        match = any(f[i] < 1 and b[i] == 1 and all(
            f[j] == 1 and b[j] == r for j in range(n+1) if j != i)
            for i in range(n+1))
        assert (d == 0) == match
        for i in range(n+1):
            assert d >= (1-f[i])*low*(1-b[i])/2
            for j in range(n+1):
                if j == i:
                    continue
                assert d >= (1-f[i])*(1-f[j])*low*(1-low)/6
                for k in range(n+1):
                    if k != i:
                        assert d >= (1-f[i])*low*(b[j]-b[k])**2/24
        return int(match)
    return 0


def main():
    grid = (Q(1), Q(1, 2), Q(1, 4))
    checked = tight = 0
    for n in (1, 2):
        for x in product(grid, repeat=3*(n+1)):
            h, m, b = x[:n+1], x[n+1:2*n+2], x[2*n+2:]
            exp = lambda f: prod(f).denominator.bit_length() - 1
            i, j = exp(b), exp(m)+exp(b)
            if i % n or j % n:
                continue
            r, s = Q(1, 2**(i//n)), Q(1, 2**(j//n))
            tight += test(h, m, b, r, s)
            checked += 1
        print(f"through {n+1} labels, {checked} checks, {tight} nondegenerate tight cases")
    a = (Q(1, 2), Q(1))
    b = a[::-1]
    assert share(a, a, b) == (Q(9, 16), Q(3, 8))
    assert share(a, b, b) == (Q(11, 16), Q(5, 16))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run the checks")
    main()
