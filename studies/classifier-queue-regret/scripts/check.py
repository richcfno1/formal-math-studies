"""Independent exhaustive checks using integer completion times and rational mixtures."""

from fractions import Fraction as F
from itertools import permutations, combinations_with_replacement
from functools import lru_cache


def completion(row):
    return sum((len(row)-i)*x for i, x in enumerate(row))


def values(points):
    pure = min(max(x, y) for x, y in points)
    mixed = F(pure)
    for x, y in points:
        for u, v in points:
            if x < y and v < u:
                a = F(y-x, y-x+u-v)
                mixed = min(mixed, (1-a)*x + a*u)
    return pure, mixed


def cut(charges):
    s = sorted(charges, key=lambda t: (t[0], -t[1]))
    return values({(sum(a for a, _ in s[:i]), sum(b for _, b in s[i:]))
                   for i in range(len(s)+1)})


def check(jobs, lo, hi):
    n = len(jobs)
    scenarios = {}
    for p in set(permutations(jobs)):
        for i in range(n+1):
            for j in range(i, n+1):
                def work(a, b):
                    return completion(p[:i]+(a,)+p[i:j]+(b,)+p[j:])
                scenarios[p[:i], p[i:j], p[j:]] = (work(lo, hi), work(hi, lo))
    a, b = (min(c) for c in zip(*scenarios.values()))
    static = {(x-a, y-b) for x, y in scenarios.values()}
    adaptive = set()
    for front in {k[0] for k in scenarios}:
        pts = [v for k, v in scenarios.items() if k[0] == front]
        # Both continuation orders are independently selectable.
        adaptive.add((min(x for x, _ in pts)-a, min(y for _, y in pts)-b))
    assert values(static) == cut([(min(t-lo, hi-t), max(t-lo, hi-t)) for t in jobs])
    assert values(adaptive) == cut([(t-lo, max(0, hi+lo-2*t)) for t in jobs])
    if jobs == (1, 3, 3) and hi == 6:
        assert (a, b) == (30, 39)
        assert scenarios[jobs, (), ()] == (34, 39)
        assert scenarios[(1, 3), (3,), ()] == (32, 42)
        print("Five jobs", values(static), values(adaptive))


def stopping(x):
    # A direct adversarial recursion on the hidden permutation.
    @lru_cache(None)
    def play(rest, height, bottom):
        stop = max(height-bottom, -sum(min(a, 0) for a in rest))
        if not rest:
            return stop
        go = max(play(rest[:i]+rest[i+1:], height+a, min(bottom, height+a))
                 for i, a in enumerate(rest))
        return min(stop, go)
    sums = {0}
    for a in x:
        sums |= {s-min(0, a) for s in sums}
    gain = sum(max(a, 0) for a in x)
    assert play(x, 0, 0) == max(min(u, gain-u) for u in sums)


if __name__ == "__main__":
    two = one = 0
    for n in range(5):
        for hi in range(2, 8):
            for jobs in combinations_with_replacement(range(1, hi+1), n):
                check(jobs, 1, hi)
                two += 1
    for n in range(8):
        for x in combinations_with_replacement((-3, -2, -1, 0, 1, 2, 3), n):
            stopping(x)
            one += 1
    print("Passed", two, "two-pull and", one, "singleton cases.")
