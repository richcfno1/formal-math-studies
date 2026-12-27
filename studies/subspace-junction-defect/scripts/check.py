"""Finite binary vector spaces as frozensets. No Lean proof depends on this search."""
from collections import defaultdict
from itertools import combinations, product
from functools import lru_cache


def enlarge(A, v):
    return A | frozenset(w ^ v for w in A)


@lru_cache(None)
def spaces(n):
    result = {frozenset([0])}
    for i in range(n):
        result = result | {enlarge(A, v) for A in result for v in range(2 ** i, 2 ** (i + 1))}
    return sorted(result, key=len)


def span(rows):
    A = frozenset([0])
    for v in rows:
        A = enlarge(A, v)
    return A


def dim(A):
    assert len(A).bit_count() == 1
    return len(A).bit_length() - 1


def observe(A, B, C, D):
    k = dim(A & B & C)
    b = dim(A & B) - k
    c = dim(A & C) - k
    d = dim(A & D) - k - b - c
    return k, dim(A) - dim(A & D), b, c, d


def code(p):
    k, o, b, c, d = p
    return k, o, b, c, b + d, c + d


def compare(p, q):
    return all(i <= j for i, j in zip(code(p), code(q)))


def overlap(p, q):
    k, o, b, c, u, v = map(min, code(p), code(q))
    return k + o + min(u + c, v + b)


def window(f, p, x, y, e):
    _, _, b, c, d = p
    _, _, l, r = f
    return (max(0, d - x - y) <= e <=
            min(d + x + y, b + d + y, c + d + y, l - b + x, r - c + x, l, r))


def ranked(f, p, x, y, t, e):
    n = sum(p)
    return (n - x <= t <= n + y and e <= t <= sum(f) - e and
            window(f, p, min(x, y + n - t), min(y, x + t - n), e))


def family_check(frame, valid):
    """Enumerate every candidate minimal obstruction on at most four profiles."""
    n = sum(frame)
    total = 0
    for t in range(1, n + 1):
        lower = {p for p in valid if sum(p) >= t}
        choices = {q: {p for p in lower if compare(p, q)} for q in valid}
        expected = min(sum(x > 0 for x in frame), n - t + 1)
        largest = 0
        for size in range(1, 5):
            for family in combinations(valid, size):
                total += 1
                k, o, b, c, u, v = map(min, zip(*(code(q) for q in family)))
                forms = [choices[q] for q in family]
                feasible = bool(lower.intersection(*forms))
                assert feasible == (t <= k + o + min(u + c, v + b))
                if not feasible and all(lower.intersection(*forms[:i], *forms[i+1:])
                                        for i in range(size)):
                    largest = size
        assert largest == expected, (frame, t, largest, expected)
    return total


def has_section(fibers):
    """Choose actual subspaces, pruning as soon as one overlap is suboptimal."""
    profiles = sorted(fibers, key=lambda p: len(fibers[p]))
    optimum = {(p, q): overlap(p, q) for p, q in product(profiles, repeat=2)}

    def visit(chosen):
        i = len(chosen)
        if i == len(profiles):
            return True
        p = profiles[i]
        for T in fibers[p]:
            if all(dim(T & S) == optimum[p, profiles[j]] for j, S in enumerate(chosen)):
                if visit(chosen + [T]):
                    return True
        return False

    return visit([])


def check_three_arms():
    """A two-dimensional diagonal in binary four-space with independent limits."""
    limits = list(product(range(2), repeat=3))
    source = (span([5, 10]), span([1, 2]), span([4, 8]))
    costs = {(x, y, lock): (2 * min(x, y) if lock else x + y) for x, y, lock in limits}

    def allowed(A, x, y, lock):
        for T in spaces(4):
            r = dim(T & A)
            if dim(A) - r <= x and dim(T) - r <= y and (not lock or dim(A) == dim(T)):
                yield T

    @lru_cache(None)
    def defect(A, B, C):
        return observe(A, B, C, span(B | C))[-1]

    sets = [{l: list(allowed(A, *l)) for l in limits} for A in source]
    assert defect(*source) == 2
    for l, m, n in product(limits, repeat=3):
        low = max(0, 2 - costs[l] - costs[m] - costs[n])
        reached = {defect(*triple) for triple in product(sets[0][l], sets[1][m], sets[2][n])}
        assert reached == set(range(low, 3))
    return len(limits) ** 3


def test(n, frame):
    k, o, b, c = frame
    S = spaces(n)
    W = list(range(k))
    B = span(1 << j for j in W + list(range(k, k + b)))
    C = span(1 << j for j in W + list(range(k + b, k + b + c)))
    D = span(1 << j for j in range(n - o))
    obs = {A: observe(A, B, C, D) for A in S}
    fibers = defaultdict(list)
    for A, p in obs.items():
        fibers[p].append(A)
    valid = {p for p in product(range(n + 1), repeat=5) if compare(p, (*frame, 0))}
    assert valid == fibers.keys()
    for A, p in obs.items():
        for q, choices in fibers.items():
            assert compare(p, q) == any(A <= U for U in choices)
            assert compare(q, p) == any(U <= A for U in choices)
            assert overlap(p, q) == max(dim(A & U) for U in choices)
    # Check exact attainable defect sets with and without a rank prescription.
    # Compute the sets by direct intersection in F_2^n, for every source.
    # Cache the formula only by the observed profile.
    predictions = {}
    for A, p in obs.items():
        if p not in predictions:
            predictions[p] = {}
            for x, y in product(range(n + 1), repeat=2):
                pairs = {(t, e) for t in range(n + 1) for e in range(n + 1)
                         if ranked(frame, p, x, y, t, e)}
                assert {e for _, e in pairs} == {e for e in range(n + 1)
                                                 if window(frame, p, x, y, e)}
                predictions[p][x, y] = pairs
        table = defaultdict(set)
        for U, q in obs.items():
            common = dim(A & U)
            table[dim(A) - common, dim(U) - common].add((dim(U), q[-1]))
        for x, y in product(range(n + 1), repeat=2):
            if x:
                table[x, y].update(table[x-1, y])
            if y:
                table[x, y].update(table[x, y-1])
            assert table[x, y] == predictions[p][x, y], (frame, p, x, y)
    if n <= 4:
        assert has_section(fibers) == (min(b, c) == 0 or b == c == 1)
    families = family_check(frame, valid) if n <= 4 else 0
    return len(S) * len(fibers), len(S) * (n + 1) ** 2, families


if __name__ == "__main__":
    frames = [(n, f) for n in range(5) for f in product(range(n + 1), repeat=4)
              if sum(f) == n]
    frames += [(5, f) for f in [(1, 0, 2, 2), (1, 1, 1, 2), (0, 0, 3, 2)]]
    pairs, boxes, families = map(sum, zip(*(test(n, f) for n, f in frames)))
    print(f"Checked {len(frames)} frames, {pairs} source and target-profile pairs,")
    print(f"{boxes} source and budget pairs, {families} family and threshold pairs.")
    print(f"Checked isometric sections on 70 frames and {check_three_arms()} three-arm limits.")
