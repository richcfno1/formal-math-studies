"""Independent finite stress tests. No result or data here enters a proof."""

from fractions import Fraction as Q
from itertools import combinations


def schedules(n, m):
    for cuts in combinations(range(1, n), m - 1):
        points = (0, *cuts, n)
        yield tuple(b - a for a, b in zip(points, points[1:]))


def rotations(g):
    return {g[k:] + g[:k] for k in range(len(g))}


def defect(g):
    n, m = sum(g), len(g)
    loss = 0
    for i in range(m):
        v = g[i:] + g[:i]
        for k in range(m):
            d = sum(v[:k]) - k * n // m
            loss += d * (d - 1)
    return loss


def orbit(g, r, A):
    # Compose the actual period map x -> a*x/(b*x+d) in forward time.
    R = 1 / r
    L, H = 1 / A, 1 / (A - 1 / (1 - r))
    capacities = [K for gap in reversed(g) for K in [L] * (gap - 1) + [H]]
    a, b, d = 1, 0, 1
    for K in capacities:
        a, b, d = R * K * a, K * b + (R - 1) * a, K * d
    start = x = (a - d) / b
    values = []
    for K in capacities:
        x = R * K * x / (K + (R - 1) * x)
        assert L <= x <= H
        values.append(x)
    assert x == start
    assert sum(1 / x for x in values) == len(values) * A - len(g) / (1 - r)
    return sum(values), sum((1 / x) ** 2 for x in values)


def compare(data, g, h, A, coeff):
    dg, qg = data[g]
    dh, qh = data[h]
    spread_loss = sum(t * t - s * s for s, t in zip(g, h))
    assert A**3 * (dh - dg) >= qh - qg >= coeff * spread_loss >= 0
    assert (dg == dh) == (qg == qh) == (h in rotations(g))


def run():
    cases = comparisons = interior = close = 0
    for n in range(1, 10):
        for m in range(1, n + 1):
            balanced = tuple((i + 1) * n // m - i * n // m for i in range(m))
            phases = rotations(balanced)
            gaps = {g: defect(g) for g in schedules(n, m)}
            assert phases == {g for g, loss in gaps.items() if loss == 0}
            for r in (Q(1, 3), Q(1, 2), Q(3, 4), Q(9, 10)):
                U = 1 / (1 - r)
                coeff = (1 - r) ** 2 * r**n / ((1 - r**n) * (1 - r**2))
                for A in (U + 1, U + 1 + m * U**3 / (2 * coeff)):
                    data = {g: orbit(g, r, A) for g in gaps}
                    d0, q0 = data[balanced]
                    budget = m * U**3 / (A - U)
                    for g, (d, q) in data.items():
                        cases += 1
                        assert q - q0 >= coeff * gaps[g]
                        assert (q == q0) == (g in phases)
                        assert abs(A**3 * (d - d0) - (q - q0)) <= budget
                        if budget < 2 * coeff:
                            close += 1
                            assert d >= d0 and (d == d0) == (g in phases)
                        if n % m == 0:
                            compare(data, balanced, g, A, coeff)
                            comparisons += 1
                        for a in range(1, min(g) + 1):
                            h = (a + n - m * a,) + (a,) * (m - 1)
                            compare(data, g, h, A, coeff)
                            comparisons += 1
                        for v in rotations(g) - {g}:
                            sums = tuple(x + y for x, y in zip(g, v))
                            if all(s % 2 == 0 for s in sums):
                                mid = tuple(s // 2 for s in sums)
                                compare(data, mid, g, A, coeff)
                                interior += 1
    # The reversal example in the notes uses a separate parameter pair.
    left = orbit((2, 1, 4), Q(2, 3), Q(4))
    right = orbit((2, 4, 1), Q(2, 3), Q(4))
    assert left[1] == right[1] == Q(109225, 2059)
    assert 37933 < 100000 * left[0] / 7 < 37934
    assert 38016 < 100000 * right[0] / 7 < 38017
    print(f"{cases} exact cycles, {close} in the certified weak-contrast regime")
    print(f"{comparisons} extremal comparisons, {interior} strict midpoint comparisons")


if __name__ == "__main__":
    run()
