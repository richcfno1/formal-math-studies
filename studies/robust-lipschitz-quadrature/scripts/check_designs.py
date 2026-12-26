"""Independent exact checks of the finite mesh formulas. No data feed into Lean."""

from itertools import combinations
from math import gcd


def meshes(n):
    """All weak compositions of n into n parts, in units of 1/n."""
    for bars in combinations(range(2 * n - 1), n - 1):
        runs = (-1,) + bars + (2 * n - 1,)
        yield tuple(b - a - 1 for a, b in zip(runs, runs[1:]))


def by_merging(gaps, mask):
    """Add squared spacings of the survivors directly around the circle."""
    n = len(gaps)
    start = next(i for i in range(n) if not mask >> i & 1)
    arc = loss = 0
    for i in range(start, start + n):
        arc += gaps[i % n]
        if not mask >> ((i + 1) % n) & 1:
            loss += arc * arc
            arc = 0
    assert arc == 0
    return loss


def costs(gaps):
    n = len(gaps)
    by_size = [0] * n
    for mask in range((1 << n) - 1):
        d = mask.bit_count()
        by_size[d] = max(by_size[d], by_merging(gaps, mask))
    assert by_size == sorted(by_size)
    return by_size


def exhaustive(n):
    count = 0
    for gaps in meshes(n):
        count += 1
        h = tuple(x - 1 for x in gaps)
        energy = sum(x * x for x in h)
        for d, loss in enumerate(costs(gaps)):
            length = d + 1
            excess = loss - n - d * length
            blocks = [sum((h + h)[i:i + length]) for i in range(n)]
            assert n * excess >= (n - length) * energy + sum(x * x for x in blocks)
            assert (excess == 0) == (energy == 0 or length == n)
            if d and gcd(n, length) == 1:
                u = pow(length, -1, n)
                assert all(-(n - u) * excess <= 2 * d * x <= u * excess for x in h)
    return count


def perturbations():
    # One hidden corruption gives d=2 and windows of length three.
    # Use a common integer scale so all tests are exact.
    for m in (100, 1000, 10000):
        # n=5, inverse of 3 mod 5 equals 2. The window sums of x are
        # [1, -4, 1, 1, 1], so the leading excess is 4m.
        x = (2, -3, 2, -3, 2)
        extra = costs(tuple(m + v for v in x))[2] - 11 * m * m
        quadratic = max(sum(x[j] ** 2 for j in range(5)
                            if (j - i) % 5 >= 3) + 1 for i in (0, 2, 3, 4))
        assert extra == 4 * m + quadratic
        # n=6, period three, every window sum vanishes.
        y = (1, -1, 0) * 2
        extra = costs(tuple(m + v for v in y))[2] - 12 * m * m
        assert extra == 2


if __name__ == "__main__":
    total = sum(exhaustive(n) for n in range(1, 8))
    perturbations()
    print(f"Passed {total} meshes, all budgets, and six local perturbations.")
