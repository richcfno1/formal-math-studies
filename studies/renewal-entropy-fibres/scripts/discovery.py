"""Reproduce the examples and seven-digit calculation. Standard library only.

The signed search uses floats for pruning. Check all reported collisions in
Z[X]/(X^3+X^2-1). No result from this script is an input to Lean.
"""

from fractions import Fraction
from itertools import combinations, product


def powers(n):
    """Coordinates of X^i in the basis (1, X, X^2)."""
    rows = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for _ in range(3, n + 1):
        rows.append(tuple(a - b for a, b in zip(rows[-3], rows[-1])))
    return rows


def moment(rows, lengths, order):
    return tuple(sum(i**order * rows[i][j] for i in lengths) for j in range(3))


def tiles():
    rows = powers(15)
    groups = {}
    for five in combinations(range(1, 15), 5):
        lengths = (*five, 15)
        if moment(rows, lengths, 0) == (1, 0, 0):
            groups.setdefault(moment(rows, lengths, 1), []).append(five)
    choices = groups[9, -18, 16]
    assert (2, 6, 8, 9, 11) in choices and (3, 4, 6, 13, 14) in choices
    print("Tiles at (9, -18, 16)", choices)


def signed_search():
    q = 0.7548776662466927
    # Test quadratic polynomials with two positive integer roots.
    tests = [(u*v, -u-v, sum(q**i * abs((i-u)*(i-v)) for i in range(1, 200)))
             for u, v in combinations(range(1, 25), 2)]
    # At index k, coordinate j is -sum_{i <= k} d_i q^(i-k) (i-k)^j.
    frontier = [(-1.0, 0.0, 0.0, "+")]
    rows = powers(42)
    for _ in range(41):
        new = []
        for x, y, z, word in frontier:
            for d, symbol in [(0, "0"), (1, "+"), (-1, "-")]:
                a, b, c = x/q - d, (y-x)/q, (z-2*y+x)/q
                if abs(a) < 1e-7 and abs(b) < 1e-5 and abs(c) < 1e-4:
                    positive = [i for i, s in enumerate(word+symbol, 1) if s == "+"]
                    negative = [i for i, s in enumerate(word+symbol, 1) if s == "-"]
                    if all(moment(rows, positive, j) == moment(rows, negative, j)
                           for j in range(3)):
                        print("Signed triple collision", word + symbol)
                        return
                if all(abs(t*a + r*b + c) <= bound + 1e-5 for t, r, bound in tests):
                    new.append((a, b, c, word + symbol))
        frontier = new
    raise RuntimeError("No exact collision passed the heuristic filter")


def seven_digits():
    # Each test below has orientation o, meaning o * cut <= k/100.
    tests = [(6, 12, 1, 866), (7, 12, 1, 670),
             (11, 23, -1, 2024), (10, 21, -1, 1374)]
    scale = Fraction(151, 200)
    upper = [10000, 7549, 5699, 4302, 3248, 2452, 1851]
    for i in range(1, 7):
        assert Fraction(upper[i]-1, 10000) <= Fraction(7548776, 10**7)**i
        assert Fraction(7548777, 10**7)**i <= Fraction(upper[i], 10000)
    words = [(1, *tail) for tail in product([-1, 0, 1], repeat=6)]
    for u, v, orientation, k in tests:
        cost = Fraction(902, 10) + (v-u)*Fraction(1258, 100)
        for j in range(v, 6, -1):
            cost = scale * (abs((j-u)*(j-v)) + cost)
        bound = Fraction(1, 1000) + scale**6 * cost
        assert bound <= Fraction(k, 100)

        def lower(digits):
            # Lower endpoint of the oriented cut, in units of 1/10000.
            total = 0
            for i, digit in enumerate(digits):
                c = orientation * (i-u) * (i-v) * digit
                total += c * (upper[i] - int(i > 0 and c > 0))
            return total

        words = [w for w in words if lower(w) <= k*100]
        print("Roots", (u, v), "bound", round(float(bound), 6), "survivors", len(words))
    assert words == [(1, -1, -1, -1, 1, 1, 1)]
    print("Forced pattern", words[0])


if __name__ == "__main__":
    tiles()
    seven_digits()
    signed_search()
