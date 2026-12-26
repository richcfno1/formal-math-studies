"""Cross-check the motif conventions and the transition on small exact inputs.

Only the Python standard library is used. Run with assertions enabled.
"""

from fractions import Fraction
from itertools import combinations, permutations, product


def compositions(n):
    if n == 0:
        yield ()
    for first in range(1, n + 1):
        for tail in compositions(n - first):
            yield (first, *tail)


def count_patterns(perm):
    up, down = 0, 0
    for a, b, c in combinations(perm, 3):
        up += a < c < b
        down += b < a < c
    return up, down


def count_layers(parts):
    up, down = 0, 0
    for a, b in combinations(parts, 2):
        up += a * b * (b - 1) // 2
        down += a * (a - 1) * b // 2
    return up, down


def layer_perm(parts):
    perm = []
    for a in parts:
        lo = len(perm)
        perm.extend(reversed(range(lo, lo + a)))
    return perm


def maximum(pairs, t):
    return max(t.denominator * u + t.numerator * d for u, d in pairs)


def permutation_checks(weights):
    total = 0
    for n in range(3, 9):
        candidates = set()
        for parts in compositions(n):
            c = count_layers(parts)
            assert c == count_patterns(layer_perm(parts))
            candidates.add(c)
        actual = set()
        for perm in permutations(range(n)):
            actual.add(count_patterns(perm))
            total += 1
        for t in weights:
            assert maximum(actual, t) == maximum(candidates, t)
    print(f"Compared {total:,} permutations of orders 3 through 8 with layered optima.")


def star_pair(arcs, w):
    def score(edges):
        return sum(
            w[i] * w[j] * w[k]
            for i, j in edges
            for root, k in edges
            if i == root and (j, k) not in edges and (k, j) not in edges
        )
    return score(arcs), score({(j, i) for i, j in arcs})


def integer_price(k):
    ab = list(combinations(k, 2))
    return sum(a*b*b for a, b in ab), sum(a*a*b for a, b in ab)


def graph_checks(weights):
    m = 4
    pairs = list(combinations(range(m), 2))
    w = (3, 2, 1, 2)
    candidates = {integer_price(k) for k in compositions(sum(w)) if len(k) <= m}
    scores = set()
    for dirs in product((-1, 0, 1), repeat=len(pairs)):
        arcs = {(i, j) if d == 1 else (j, i)
                for (i, j), d in zip(pairs, dirs) if d}
        scores.add(star_pair(arcs, w))
    for t in weights:
        assert maximum(scores, t) <= maximum(candidates, t)
    for k in compositions(8):
        assert star_pair(set(combinations(range(len(k)), 2)), k) == integer_price(k)
        a, b = integer_price(k)
        c, d = count_layers(k)
        cross = sum(x*y for x, y in combinations(k, 2))
        assert a - 2*c == b - 2*d == cross
    print("Checked 729 oriented graphs with fixed masses and all compositions of 8.")


def phase(x):
    return 1 - 4*x + 4*x*x - 4*x**3


if __name__ == "__main__":
    lo, hi = Fraction(0), Fraction(1)
    for _ in range(60):
        mid = (lo + hi) / 2
        if phase(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert phase(lo) > 0 > phase(hi)
    print(f"Transition near {float(lo):.12f}, bracket width {hi - lo}.")
    coeffs = [Fraction(0), Fraction(1, 10), lo, hi, Fraction(1, 2), Fraction(1)]
    permutation_checks(coeffs)
    graph_checks(coeffs)
