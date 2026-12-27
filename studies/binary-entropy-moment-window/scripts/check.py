"""Small finite checks. Moments are rational and entropy comparisons are numerical."""

from fractions import Fraction as F
from itertools import combinations, product
from math import log, sqrt


def entropy(p):
    if p <= 0 or p >= 1:
        assert -1e-12 <= p <= 1 + 1e-12
        return 0
    return -p * log(p) - (1 - p) * log(1 - p)


def test(a, b, prior, symmetric):
    count = 0
    for xs in combinations([-a, -a / 2, F(0), b / 2, b], 4):
        for ws in product(range(1, 7), repeat=4):
            def mean(f):
                return sum(w * f(x) for w, x in zip(ws, xs)) / sum(ws)

            if mean(lambda x: x):
                continue
            v = mean(lambda x: x**2)
            z = mean(lambda x: x**3) / v
            d = a * b - v
            left, right = v / a - a, b - v / b
            assert left <= z <= right
            center = b - a - (b - a) * d / (2 * v)
            opt = max(left, min(center, right))
            assert (opt in (left, right)) == (2 * v <= max(a * (b - a), b * (a - b)))

            for noise in ([0, F(1, 8), F(3, 4)] if symmetric else [0]):
                slope = 1 - 2 * noise

                def f(x):
                    return entropy(noise + slope * (prior + x))

                def upper(y):
                    u = (sqrt(y**2 + 4 * v) - y) / 2
                    r = v / u
                    return (r * f(-u) + u * f(r)) / (u + r)

                def lower(y):
                    t = (b - a - y) * v / d
                    assert -v / b <= t <= v / a
                    ends = (v + b*t)*f(-a)/(a + t) + (v - a*t)*f(b)/(b - t)
                    return ends / (a + b) + d * f(t) / ((a + t) * (b - t))

                val = mean(f)
                k = 4 * slope**4 / 3
                for lo, hi in ([(z, z), (opt, b - a)] if symmetric else [(z, z)]):
                    t = (b - a - lo) * v / d
                    assert lower(lo) + k * mean(lambda x: (a+x)*(b-x)*(x-t)**2) <= val + 1e-10
                    assert upper(hi) - k * mean(lambda x: (x*x-hi*x-v)**2) >= val - 1e-10
                count += 1
    return count


if __name__ == "__main__":
    print("Interior cases", sum(test(F(a, 10), F(b, 10), F(k, 10), False)
                                for k in range(2, 9)
                                for a in range(1, k) for b in range(1, 10 - k)))
    print("Full window cases", sum(test(F(k, 10), F(10-k, 10), F(k, 10), True)
                                   for k in range(1, 10)))
