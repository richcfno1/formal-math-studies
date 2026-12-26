"""Independent rational checks of measurements, twin networks and row counts."""

from fractions import Fraction as Q
from itertools import product
from random import Random


def solve(a, b):
    n = len(a)
    rows = [list(map(Q, r)) + [Q(v)] for r, v in zip(a, b)]
    for i in range(n):
        p = rows[i][i]
        assert p
        rows[i] = [x / p for x in rows[i]]
        for j in range(n):
            if j != i:
                rows[j] = [x - rows[j][i] * y for x, y in zip(rows[j], rows[i])]
    return [r[-1] for r in rows]


def measure(net, g):
    bypass, a, c, leaks = net
    rows = [[-x for x in row] for row in c]
    for i in range(len(a)):
        rows[i][i] = a[i] + leaks[i] + sum(c[i]) + g[i]
    u = solve(rows, a)
    return bypass + sum(x * (1 - v) for x, v in zip(a, u)), u


def twin(high):
    a = [Q(1, 7) if h else Q(1, 2) for h in high]
    leakage = [Q(0) if h else Q(1, 2) for h in high]
    n = len(a)
    return sum(Q(1, 4) for h in high if h), a, [[0] * n for _ in a], leakage


def binary(net):
    n = len(net[1])
    return {g: measure(net, g)[0] for g in product(range(2), repeat=n)}


def main():
    rng = Random(23)
    count = 0
    for n in range(1, 6):
        for _ in range(10):
            a = [rng.randrange(1, 6) for i in range(n)]
            c = [[0] * n for i in range(n)]
            for i in range(n):
                for j in range(i):
                    c[i][j] = c[j][i] = rng.randrange(6)
            net = 0, a, c, [rng.randrange(6) for i in range(n)]
            g = [Q(rng.randrange(11), 10) for i in range(n)]
            h = [Q(rng.randrange(11), 10) for i in range(n)]
            r, u = measure(net, g)
            s, v = measure(net, h)
            assert all(0 < z <= 1 for z in u + v)
            assert r - s == sum((x - y) * ai * bi for x, y, ai, bi in zip(g, h, u, v))
            count += 1
    print("Reciprocity checks", count)
    n = 4
    twins = {bits: twin(bits) for bits in product((0, 1), repeat=n)}
    for network in twins.values():
        assert all(amp == Q(n, 4) + Q(sum(g), 8) for g, amp in binary(network).items())
    # Each pair gets the same intermediate setting. On K4 the sharp
    # number of separating rows is two, attained by a balanced split.
    rows = [r for r in product((0, Q(1, 2)), repeat=n) if sum(r) == 1]

    def sig(network):
        return tuple(measure(network, r)[0] for r in rows)

    codes = list(map(sig, twins.values()))
    dist = min(sum(a != b for a, b in zip(x, y))
               for i, x in enumerate(codes) for y in codes[:i])
    assert dist == 2
    print("Indistinguishable binary networks", len(twins))
    print("Minimum distance for K4 pair masks", dist)

    # Count forced unordered pairs independently for 5 through 8 taps.
    for n in range(5, 9):
        distances = []
        for signs in product((-1, 0, 1), repeat=n):
            if any(signs):
                weight = sum(len({a, b} - {0}) == 1
                             for i, a in enumerate(signs) for b in signs[:i])
                distances.append(weight)
        assert min(distances) == n - 1
        print("Tap count", n, "minimum forced rows", min(distances))


if __name__ == "__main__":
    main()
