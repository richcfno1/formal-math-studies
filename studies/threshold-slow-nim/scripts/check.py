"""Independent game-tree regression tests, with no inputs to Lean."""
from functools import cache
from itertools import combinations, combinations_with_replacement


def successors(k, x):
    live = tuple(i for i, h in enumerate(x) if h > 0)
    for a in range(k, len(live) + 1):
        for pick in combinations(live, a):
            yield a, tuple(sorted(h - (i in pick) for i, h in enumerate(x)))


@cache
def solve(k, x):
    """Returns losing status, optimal duration, maximum duration and best sizes."""
    options = [(a, solve(k, y)) for a, y in successors(k, x)]
    if not options:
        return True, 0, 0, frozenset()
    longest = 1 + max(row[2] for _, row in options)
    wins = [(a, row[1]) for a, row in options if row[0]]
    if wins:
        best = min(duration for _, duration in wins)
        assert all(duration == best for _, duration in wins)
        return False, best + 1, longest, frozenset(a for a, _ in wins)
    best = max(row[1] for _, row in options)
    sizes = frozenset(a for a, row in options if row[1] == best)
    return True, best + 1, longest, sizes


def cap(x, t):
    return sum(min(i, t) for i in x)


def rank(k, x):
    return max(t for t in range(sum(x) // k + 1) if cap(x, t) >= k * t)


def check(k, x):
    loser, duration, longest, sizes = solve(k, x)
    assert longest == rank(k, x)
    lo = tuple(a // 2 for a in x)
    hi = tuple((a + 1) // 2 for a in x)
    m = rank(k, lo)
    assert loser == (m == rank(k, hi))
    assert duration == 2 * m + (not loser)
    support = sum(a > 0 for a in x)
    if loser:
        bound = cap(hi, m) - k * (m - 1) if m else 0
        expected = set(range(k, min(support, bound) + 1))
    else:
        pivot = cap(hi, m + 1) - k * m
        expected = set(range(max(k, pivot - k + 1), min(support, pivot) + 1))
    assert sizes == expected
    z = tuple(min(h, longest) for h in x)
    assert solve(k, z) == solve(k, x)
    s, o = sum(z) % (2 * k), sum(a % 2 for a in z)
    assert loser == (o <= s and s + o <= 2 * (k - 1))


def main():
    boards = 0
    for n in range(1, 8):
        for k in range(1, n + 1):
            for x in combinations_with_replacement(range(6), n):
                check(k, x)
                boards += 1
    print(f"Checked {boards} boards with thresholds, including all zero heights.")
    for n in range(2, 10):
        for k in range(1, n + 1):
            for a in range(k, n + 1):
                x = (0,) * (n - a) + ((1,) * k if a == k else
                    (1,) * (a - k - 1) + (2 * k - 1,) * (k + 1))
                if max(x) <= 5 or n <= 5:
                    assert solve(k, x)[3] == {a}
                else:
                    p = rank(k, tuple(h // 2 for h in x))
                    hi = tuple((h + 1) // 2 for h in x)
                    assert cap(hi, p + 1) - k * p == a + k - 1
    print("Checked the forced-cardinality construction through width 9.")
    for x in ((1, 1, 2, 2, 2), (2, 2, 2, 2), (1, 1, 2, 4)):
        print(f"k=3, x={x}, losing={solve(3, x)[0]}, duration={solve(3, x)[1]}")


if __name__ == "__main__":
    main()
