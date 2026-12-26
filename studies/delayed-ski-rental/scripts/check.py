"""Exact, finite experiments independent of Lean. Run without -O.

The first checks compute payoffs by stopping actual seasons on reports.
The second checks manufacture all three-way purchase patterns and compare
the resulting policies at every corner of their parameter cubes.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def matrix(c, r):
    b = len(c) - 1
    days = range(b + 1)
    return [[b + i - h + r * sum(w * max(h - i - d, 0) for w, d in c[i])
             if i <= h else 0 for i in days] for h in days]


def actual(b, reports, i, r, h):
    """Uncompressed gap for a deterministic threshold i and silent deadline h."""
    def realized(delay):
        end = min(h, i + delay)
        buyer = b + 1 + i if i <= end else end + 1
        return buyer - r * min(end + 1, b + 1)
    return sum(w * realized(d) for w, d in reports)


def prices(c, r):
    m = matrix(c, r)
    b = len(c) - 1
    y = [Q(0)] * len(c)
    for i, col in reversed(list(enumerate(zip(*m)))):
        y[i] = max(0, 1 - dot(col, y)) / Q(b)
    return y


def trial(c, r):
    b = len(c) - 1
    days = range(b + 1)
    m = matrix(c, r)
    rhs = [(r - 1) * (i + 1) for i in days]
    y = prices(c, r)
    x = [Q(0)] * len(c)
    for j, a in enumerate(m):
        if y[j]:
            x[j] = min(1 - sum(x), (rhs[j] - dot(a, x)) / b)
    score = dot(rhs, y)
    assert all(dot(col, y) >= 1 for col in zip(*m))
    assert min(x) >= 0 and sum(x) == min(score, 1)
    for h in days:
        assert dot(m[h], x) <= rhs[h]
        for i in days:
            assert actual(b, c[i], i, r, h) == m[h][i] - rhs[h]
    # Include thresholds beyond b and a buyer who never buys (i > 2b+1).
    for i in range(2*b + 3):
        col = min(i, b)
        gap = actual(b, c[col], i, r, 2*b + 1)
        assert gap >= m[b][col] - rhs[b] + int(i > b)
    return score


def bracket(c, bits=24):
    b = len(c) - 1
    lo, hi = Q(1), 1 + Q(b, b + 1)
    for _ in range(bits):
        r = (lo + hi) / 2
        score = (r - 1) * dot(range(1, b + 2), prices(c, r))
        if score >= 1:
            hi = r
        else:
            lo = r
    assert trial(c, lo) < 1 <= trial(c, hi)
    return lo, hi


def solve_equalities(a):
    """A square system in augmented form. Reject dependent constraints."""
    a = [list(row) for row in a]
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return None
        a[i], a[pivot] = a[pivot], a[i]
        a[i] = [u / a[i][i] for u in a[i]]
        for j in range(len(a)):
            if j != i and a[j][i]:
                a[j] = [u - a[j][i]*v for u, v in zip(a[j], a[i])]
    return [row[-1] for row in a]


def direct_feasible(c, r):
    """Enumerate vertices directly from stopping costs and the simplex.

    This finite cross-check includes a late day and a never-purchase option.
    It does not use the loss matrix, the triangular algorithms or the dual.
    """
    b = len(c) - 1
    horizon = 2*b + 1
    options = [*range(b + 2), horizon + 1]
    rows = [[actual(b, c[min(i, b)], i, r, h) for i in options]
            for h in range(horizon + 1)]
    # At a vertex with k positive entries the active stopping constraints
    # must include k - 1 rows independent modulo the normalization row.
    for k in range(1, len(options) + 1):
        for support in combinations(range(len(options)), k):
            reduced = [[row[i] for i in support] for row in rows]
            for active in combinations(reduced, k-1):
                v = solve_equalities([[Q(1)]*(k+1)] + [row + [Q(0)] for row in active])
                if v and min(v) >= 0 and all(dot(row, v) <= 0 for row in reduced):
                    return True
    return False


def check_pattern(pattern):
    b = len(pattern)
    pattern += "A"
    days = range(b + 1)
    first = [0] + [i + 1 for i in days if pattern[i] == "A"]
    gaps = [j - i for i, j in zip(first, first[1:])]
    phi = prod(1 + Q(d, b) for d in gaps)
    r = phi / (phi - 1)
    screening = [[(Q(1), b if flag == "A" else 0)] for flag in pattern]
    y = prices(screening, r)
    q = []
    for i, flag in enumerate(pattern):
        hidden = sum((b + i - h)*y[h] for h in range(i, b + 1))
        fast = sum((b + (r-1)*(h-i))*y[h] for h in range(i, b + 1))
        if flag == "T":
            assert hidden < 1 < fast
            q.append((1-hidden)/(fast-hidden))
        else:
            q.append(Q(flag == "F"))
    channel = [[(a, 0), (1-a, b)] for a in q]
    assert trial(channel, r) == 1 and prices(channel, r) == y
    m = matrix(channel, r)
    for i, col in enumerate(zip(*m)):
        assert (y[i] > 0) == (pattern[i] == "A")
        assert (dot(col, y) > 1) == (pattern[i] == "F")
    rhs = [(r - 1) * (i + 1) for i in days]
    policies = set()
    for bits in product((0, 1), repeat=pattern.count("T")):
        choice = iter(bits)
        x = [Q(0)] * len(pattern)
        for i, flag in enumerate(pattern):
            free = rhs[i] - dot(m[i], x)
            assert free > 0
            if flag == "A" or (flag == "T" and next(choice)):
                x[i] = free / b
        assert sum(x) == 1 and x[b] > 0
        assert all(dot(a, x) <= u for a, u in zip(m, rhs))
        policies.add(tuple(x))
    assert len(policies) == 2 ** pattern.count("T")
    return len(policies)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions.")
    rng = Random(707)
    deterministic = stochastic = patterns = vertices = direct = 0
    for b in range(1, 9):
        previous = Q(2)
        for d in range(b + 1):
            c = [[(Q(1), d)] for _ in range(b + 1)]
            lo, hi = bracket(c)
            assert hi < previous
            previous = lo
            if d == b:
                classical = 1 / (1 - Q(b, b+1)**(b+1))
                assert lo <= classical <= hi
            if (b, d) == (2, 1):
                assert lo <= Q(3, 2) <= hi
                assert prices(c, Q(3, 2)) == [0, Q(1, 4), Q(1, 2)]
        if b <= 4:
            for ds in product(*(range(b + 1 - i) for i in range(b + 1))):
                c = [[(Q(1), d)] for d in ds]
                lo, hi = bracket(c, bits=12)
                if b <= 2:
                    assert not direct_feasible(c, lo) and direct_feasible(c, hi)
                    direct += 1
                deterministic += 1
            for pattern in product("ATF", repeat=b):
                vertices += check_pattern("".join(pattern))
                patterns += 1
        for j in range(8):
            channel = [[(Q(1, 4), rng.randrange(2*b + 2)) for _ in range(4)]
                       for _ in range(b + 1)]
            lo, hi = bracket(channel, bits=12)
            if b <= 2 and j < 2:
                assert not direct_feasible(channel, lo) and direct_feasible(channel, hi)
                direct += 1
            stochastic += 1
    print(f"PASS: {direct} pairs of direct rational feasibility checks")
    print("PASS: strict constant-delay ladders for B = 2,...,9")
    print(f"PASS: {deterministic} deterministic calendars, {stochastic} stochastic channels")
    print(f"PASS: {patterns} prescribed patterns, {vertices} different corners counted by pattern")


if __name__ == "__main__":
    main()
