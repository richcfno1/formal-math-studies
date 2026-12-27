"""Finite adversarial checks using only Python's standard library."""

from collections import Counter, defaultdict
from itertools import combinations_with_replacement, permutations
from math import comb, factorial


def hits(board, perms):
    """Reverse row order relative to the formalization."""
    return Counter(sum(row < h for row, h in zip(p, board)) for p in perms)


def rook_counts(board):
    """Process columns and track the occupied rows by a bit mask."""
    ways = Counter({0: 1})
    for height in board:
        new = ways.copy()
        for mask, count in ways.items():
            for row in range(height):
                bit = 1 << row
                if not mask & bit:
                    new[mask | bit] += count
        ways = new
    result = Counter()
    for mask, count in ways.items():
        result[mask.bit_count()] += count
    return result


def is_terminal(roots):
    """Classify by the removable entries, independently of the band formula."""
    count = Counter(roots)
    loose = [x for x in roots if count[x] > 1 or
             (x <= 0 and x == min(roots)) or (x >= 1 and x == max(roots))]
    return max(loose) - min(loose) <= 1


def cost(hist, t):
    return sum(max(h - t, 0) * c for h, c in hist.items())


def square(hist):
    return sum(h * h * c for h, c in hist.items())


def energy(roots):
    return sum(x * x for x in roots)


def wider(x, y):
    return all(sum(x[:k]) <= sum(y[:k]) for k in range(1, len(x)))


def check(n):
    classes = defaultdict(dict)
    perms = list(permutations(range(n)))
    for board in combinations_with_replacement(range(n + 1), n):
        roots = tuple(sorted(h - i for i, h in enumerate(board)))
        group = classes[sum(board)]
        hist = hits(board, perms)
        assert set(hist) == set(range(max(roots), n + min(roots)))
        if roots in group:
            assert hist == group[roots][0]
            continue
        rooks = rook_counts(board)
        for k in range(n + 1):
            assert sum(comb(h, k) * c for h, c in hist.items()) == \
                factorial(n - k) * rooks[k]
        group[roots] = hist, rooks
    pairs = 0
    for area, group in classes.items():
        winner, = [r for r in group if is_terminal(r)]
        q, rem = divmod(area, n)
        for r, (p, a) in group.items():
            assert wider(r, winner)
            assert min(p) <= q and max(p) >= q + bool(rem)
            if r != winner:
                assert energy(r) - energy(winner) >= 2
            for s, (u, b) in group.items():
                if r == s or not wider(r, s):
                    continue
                pairs += 1
                assert square(u) - square(p) == \
                    factorial(max(n - 2, 0)) * (energy(r) - energy(s))
                for t in range(n + 1):
                    assert cost(p, t) <= cost(u, t)
                    assert (cost(p, t) < cost(u, t)) == (min(u) < t < max(u))
                for k in range(2, n + 1):
                    assert (a[k] < b[k]) if b[k] else a[k] == 0
    return comb(2 * n, n), sum(map(len, classes.values())), pairs


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    totals = [check(n) for n in range(1, 8)]
    print("boards, root multisets, strict ordered pairs:", *(sum(c) for c in zip(*totals)))
