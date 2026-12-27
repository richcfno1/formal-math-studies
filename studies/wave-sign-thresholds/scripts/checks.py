"""Compare the gain test against direct rational linear feasibility."""
from fractions import Fraction as F
from itertools import product
from random import Random

rng = Random(127)


def graph_test(rows, neighbors, sig, cap):
    """Keep the strongest (gain, strict) pair between ordered sites."""
    n = len(sig)
    edge = {(u, u): (F(1), False) for u in range(n)}

    def insert(i, j, g, d):
        edge[i, j] = max(edge.get((i, j), (F(0), False)), (g, d))

    for i, (j, a, k, b) in enumerate(rows):
        if sig[i]:
            continue
        for sign in (1, -1):
            spatial = [sign*sig[u] for u in neighbors[i]]
            if -1 in spatial:
                continue
            strict = 1 in spatial
            x, y = sign*a*sig[j], sign*b*sig[k]
            if x < 0 < y:
                insert(j, k, F(-x, y), strict)
            elif y < 0 < x:
                insert(k, j, F(-y, x), strict)
            elif max(x, y) <= 0 and (min(x, y) < 0 or strict):
                return False

    for pivot in range(n):
        prev = dict(edge)
        for (i, j), (a, d) in prev.items():
            if j == pivot:
                for (k, v), (b, e) in prev.items():
                    if k == pivot:
                        insert(i, v, a*b, d or e)
    return all(val <= (F(1 if i == j else cap), False)
               for (i, j), val in edge.items())


def feasible(rows, neighbors, sig, cap):
    """Eliminate site magnitudes and positive forces by Fourier-Motzkin."""
    # Inequalities are c[0] + sum(c[i]*x[i]) >= 0, with a strict flag.
    terms = set()

    def lower(c, strict=False):
        terms.add((tuple(sorted((i, v) for i, v in c.items() if v)), strict))

    for i, s in enumerate(sig):
        if s:
            lower({i+1: 1, 0: -1})
            lower({i+1: -1, 0: cap})
    next_var = len(sig)+1
    for i, (j, a, k, b) in enumerate(rows):
        if sig[i]:
            continue
        c = {j+1: sig[j]*a}
        c[k+1] = c.get(k+1, 0)+sig[k]*b
        for u in neighbors[i]:
            if sig[u]:
                c[next_var] = -sig[u]
                lower({next_var: 1}, True)
                next_var += 1
        lower(c)
        lower({j: -v for j, v in c.items()})
    for idx in range(next_var-1, 0, -1):
        current, terms = terms, set()
        up, down = [], []
        for term, strict in current:
            c = dict(term)
            a = c.pop(idx, 0)
            if a:
                (up if a > 0 else down).append((a, c, strict))
            else:
                terms.add((term, strict))
        for a, u, d in up:
            for b, v, e in down:
                lower({j: a*v.get(j, 0)-b*u.get(j, 0) for j in u.keys() | v.keys()},
                      d or e)
    return all(dict(t).get(0, 0) >= int(strict) for t, strict in terms)


def test():
    count = yes = 0
    for n in (6, 8, 10):
        cases = product((-1, 0, 1), repeat=n) if n == 6 else (
            [rng.randrange(-1, 2) for _ in range(n)] for _ in range(600))
        for sig in cases:
            # Time is cyclic. Two sites per slice, possibly disconnected.
            rows = [((i-2) % n, rng.randint(1, 4), (i+2) % n, rng.randint(1, 4))
                    for i in range(n)]
            active = [rng.randrange(2) for _ in range(n//2)]
            neighbors = [[i ^ 1] if active[i//2] else [] for i in range(n)]
            for cap in (1, 2, 4, 8):
                x = graph_test(rows, neighbors, sig, cap)
                assert x == feasible(rows, neighbors, sig, cap)
                count += 1
                yes += x
    # Two opposing nonzero samples and a one-sided spatial forcing at index 0.
    sig = [0, 1, -1, 1]
    rows = [(1, 1, 2, 3)]*4
    assert graph_test(rows, [[], [], [], []], sig, 3)
    assert not graph_test(rows, [[3], [], [], [0]], sig, 3)
    assert graph_test(rows, [[3], [], [], [0]], sig, F(301, 100))
    # Check the global endpoint by enumerating all silent sign assignments.
    # Time-major ordering puts the sensors at indices 0, 3, 4, 7.
    endpoints = 0
    for r, edge in product((F(1), F(3, 2), F(5)), (False, True)):
        data = [((i-2) % 8, r if i == 0 else 1, (i+2) % 8, r+1 if i == 4 else 1)
                for i in range(8)]
        nb = [[1], [0]] if edge else [[], []]
        nb += [[], [], [5], [4], [], []]
        for cap in (1, r, r+F(1, 100)):
            possible = False
            for vals in product((-1, 0, 1), repeat=4):
                if not any(vals):
                    continue
                signs = [0, *vals[:2], 0, 0, *vals[2:], 0]
                possible |= graph_test(data, nb, signs, cap)
                endpoints += 1
            assert possible == ((r < cap) if edge else (r <= cap))
    print(f"Passed {endpoints} cylinder cases.")
    print(f"Passed {count} comparisons ({yes} feasible) and three endpoint tests.")


if __name__ == "__main__":
    test()
