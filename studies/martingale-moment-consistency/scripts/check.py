"""Exact finite martingale scan and independent checks, with no dependencies."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from random import Random


def check_law(p):
    assert sum(p.values()) == 1 and min(p.values()) > 0
    assert all(abs(x) <= 1 for x in p)


def expectation(p, f):
    return sum(w * f(x) for x, w in p.items())


def moments(p):
    return expectation(p, abs), expectation(p, lambda x: x*x)


def radial(p):
    masses = defaultdict(F)
    for x, w in p.items():
        masses[abs(x)] += w
    return sorted(masses.items())


def interval(p, b):
    """Compute the endpoints by raising all magnitudes below a common level."""
    if not expectation(p, abs) <= b <= 1:
        return None
    spare = b - expectation(p, abs)
    weight = consumed = F(0)
    for x, w in radial(p) + [(F(1), F(0))]:
        if weight and spare + consumed <= weight*x:
            t = (spare + consumed) / weight
            assert expectation(p, lambda y: max(abs(y), t)) == b
            return expectation(p, lambda y: max(abs(y), t)**2), b
        weight += w
        consumed += w*x
    raise AssertionError("Level calculation failed")


def cutoff(p, gain, delta):
    """Solve the piecewise linear cost equation from left to right."""
    slope = gain
    numerator = delta
    for x, w in radial(p) + [(F(1), F(0))]:
        if slope and numerator <= x*slope:
            return numerator / slope
        numerator += w*x*x
        slope += w*x
    raise AssertionError("Cost equation has no root in the unit interval")


def advance(p, b, target):
    a, old = moments(p)
    if b < a or target > b or target < old or b > 1:
        return None
    if target == old:
        return p if a == b else None
    t = cutoff(p, b-a, target-old)
    capacity = expectation(p, lambda x: max(0, t-abs(x)))
    if b-a > capacity:
        return None
    alpha = (b-a)/capacity if capacity else F(0)
    out = defaultdict(F)
    for x, prob in p.items():
        if abs(x) >= t:
            out[x] += prob
            continue
        u = abs(x) + alpha*(t-abs(x))
        row = {t: (u+x)/(2*t), -t: (u-x)/(2*t), F(0): 1-u/t}
        assert sum(row.values()) == 1 and min(row.values()) >= 0
        assert expectation(row, lambda y: y) == x
        for y, w in row.items():
            if w:
                out[y] += prob*w
    check_law(out)
    assert moments(out) == (b, target)
    return dict(out)


def scan(p, data):
    check_law(p)
    for b, target in data:
        p = advance(p, b, target)
        if p is None:
            break
    return p


def dominates(p, q):
    """Check every real threshold by minimizing piecewise quadratics."""
    jumps = defaultdict(F)
    for x, w in radial(q):
        jumps[x] += w
    for x, w in radial(p):
        jumps[x] -= w
    jumps[F(0)] += 0
    jumps[F(1)] += 0
    xs = sorted(jumps)
    for l, r in zip(xs, xs[1:]):
        active = [(x, w) for x, w in jumps.items() if x > l]
        a = sum((w for x, w in active), F(0))
        b = sum((w*x for x, w in active), F(0))
        c = sum((w*x*x for x, w in active), F(0))
        checks = [l, r]
        if a > 0 and l < b/a < r:
            checks.append(b/a)
        if any(a*t*t - 2*b*t + c < 0 for t in checks):
            return False
    return True


def simulate(p, grid, rng):
    q = defaultdict(F)
    for x, w in p.items():
        left = rng.choice([y for y in grid if y <= x])
        right = rng.choice([y for y in grid if y >= x])
        if left == x or right == x:
            q[x] += w
        else:
            q[left] += w*(right-x)/(right-left)
            q[right] += w*(x-left)/(right-left)
    check_law(q)
    return dict(q)


def paths():
    rng = Random(9137)
    grid = [F(i, 12) for i in range(-12, 13)]
    count = 0
    for _ in range(120):
        x, y = rng.sample(grid, 2)
        w = F(rng.randint(1, 9), 10)
        q = p = {x: w, y: 1-w}
        for k in range(1, 9):
            q = simulate(q, grid, rng)
            p = advance(p, *moments(q))
            assert p and len(p) <= 3 + 2*k
            assert dominates(p, q)
            assert expectation(p, lambda z: z) == expectation(q, lambda z: z)
            count += 1
    return count


def grid_tests():
    grid = [F(i, 12) for i in range(13)]
    count = success = 0
    for x, y in combinations(grid, 2):
        p = {-x: F(2, 3), y: F(1, 3)}
        for b in grid:
            bounds = interval(p, b)
            targets = grid if not bounds else grid + list(bounds)
            for value in targets:
                q = advance(p, b, value)
                assert (q is not None) == (bounds is not None and bounds[0] <= value <= bounds[1])
                success += int(q is not None)
                count += 1
    return count, success


def obstruction():
    data = [(F(1, 4), F(1, 4)), (F(1, 2), F(3, 8)), (F(9, 16), F(99, 256))]
    p = {F(0): F(1)}
    assert all(scan(p, pair) for pair in combinations(data, 2))
    assert scan(p, data) is None
    q = scan(p, data[:2])
    assert interval(q, data[2][0])[0] == F(25, 64)


if __name__ == "__main__":
    obstruction()
    print("Interval comparisons and accepted inputs", grid_tests())
    print("Martingale transitions with all thresholds checked", paths())
