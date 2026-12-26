"""Small exact tests for the rent study. Uses the Python standard library only.

Enumerate prices and permutations directly. Compare their results to the
closure formulas, probe signatures, threshold encoding and rounding predictions.
No output from this script is consumed by Lean.
"""

from itertools import permutations, product


def close(w):
    d = [list(row) for row in w]
    for k in range(len(d)):
        d = [[min(x, d[i][k] + d[k][j]) for j, x in enumerate(row)]
             for i, row in enumerate(d)]
    return d


def supports(w, x):
    return all(x[i] - x[j] <= v for i, row in enumerate(w) for j, v in enumerate(row))


def below(x, y):
    return all(a <= b for a, b in zip(x, y))


def supported(w, levels):
    return [x for x in product(levels, repeat=len(w)) if supports(w, x)]


def matrices(n, labels):
    for values in product(labels, repeat=n*(n-1)):
        it = iter(values)
        yield tuple(tuple(0 if i == j else next(it) for j in range(n)) for i in range(n))


def compare_permutations(w):
    n = len(w)
    d = close(w)
    feasible = all(d[i][i] == 0 for i in range(n))
    # A supporting price can be translated to have minimum 0, hence maximum <= 2.
    points = supported(w, range(3))
    assert feasible == bool(points)
    if not feasible:
        return 0
    other_losses = [sum(w[i][j] for i, j in enumerate(e))
                    for e in permutations(range(n)) if e != tuple(range(n))]
    for i, j in product(range(n), repeat=2):
        assert d[i][j] == max(x[i] - x[j] for x in points)
    no_ties = all(i == j or d[i][j] + d[j][i] > 0 for i, j in product(range(n), repeat=2))
    assert no_ties == all(x > 0 for x in other_losses)
    return 1


def events(d, a, b):
    thresholds = [(i, t) for i in range(len(a)) for t in range(a[i]+1, b[i]+1)]
    implications = [(k, j)
                    for k, (i, t) in enumerate(thresholds)
                    for j, (v, s) in enumerate(thresholds)
                    if s + d[i][v] <= t]
    return {sum(a) + sum(z) for z in product(range(2), repeat=len(thresholds))
            if all(z[k] <= z[j] for k, j in implications)}


def market(w):
    n = len(w)
    d = close(w)
    points = supported(w, range(4))
    largest = max(sum(d[i][j] + d[j][i] == 0 for j in range(n)) for i in range(n))
    gaps, errors, boxes, encoded = 0, 0, 0, 0
    for a in points:
        for b in points:
            if not below(a, b):
                continue
            boxes += 1
            totals = sorted({sum(x) for x in points if below(a, x) and below(x, b)})
            if sum(b) - sum(a) <= 5:
                assert events(d, a, b) == set(totals)
                encoded += 1
            for lo, hi in zip(totals, totals[1:]):
                gaps = max(gaps, hi-lo)
                for t in range(lo, hi+1):
                    errors = max(errors, min(t-lo, hi-t))
    assert (gaps, errors) == (largest, largest//2)
    # With W >= 0 every price can be capped at 3 when floors are at most 3.
    costs = [(sum(x), x) for x in points]
    bits = 0
    for i in range(n):
        for h in range(1, 4):
            allowed = [(c, x) for c, x in costs if x[i] >= h]
            base = min(c for c, x in allowed)
            assert base == sum(max(0, h-v) for v in d[i])
            for j in range(n):
                pair = min(c for c, x in allowed if x[j] >= 1)
                assert (pair == base) == (h > d[i][j])
                bits += 1
    return boxes, encoded, bits


def rounding(w):
    n = len(w)
    weaker = [[x + (i != j) for j, x in enumerate(row)] for i, row in enumerate(w)]
    cents = supported(weaker, range(3))
    trials = 0
    for q in (2, 3):
        fine = [[q*x for x in row] for row in w]
        for p in supported(fine, range(2*q+1)):
            if sum(p) % q:
                continue
            trials += 1
            assert any(sum(x)*q == sum(p) and all(-q < q*i-j < q for i, j in zip(x, p))
                       for x in cents)
    return trials


def replicated():
    """Use actual integral valuation errors to test binary-price realizations."""
    cases = 0
    for k in range(1, 4):
        for weights in product((1, 2), repeat=k):
            copies = [i for i, size in enumerate(weights) for _ in range(size)]
            n = len(copies)
            # Because a violation is witnessed by one row, test independently
            # all reports reachable by changing one row in the L1 ball of radius 1.
            shocks = [[0]*n] + [[sign*int(i == j) for j in range(n)]
                                  for i in range(n) for sign in (-1, 1)]
            for r in matrices(k, (0, 1)):
                # Zero entries of r encode a reflexive relation.
                reports = [[2 if a == b else 1-r[i][j] for b, j in enumerate(copies)]
                           for a, i in enumerate(copies)]
                predicted = {sum(i*j for i, j in zip(weights, z))
                             for z in product((0, 1), repeat=k) if supports(r, z)}
                actual = set()
                for x in product((0, 1), repeat=n):
                    if all(reports[a][a]+s[a]-x[a] >= reports[a][b]+s[b]-x[b]
                           for a in range(n) for b in range(n) for s in shocks):
                        actual.add(sum(x))
                assert actual == predicted
                cases += 1
    return cases


def main():
    candidates = feasible = trials = 0
    for n in range(1, 4):
        for w in matrices(n, (-1, 0, 1, 2)):
            candidates += 1
            feasible += compare_permutations(w)
    print(f"Signed matrices: {candidates}, including {feasible} supported assignments.")
    boxes = encoded = bits = markets = 0
    for n in range(1, 4):
        for w in matrices(n, (0, 1, 2)):
            markets += 1
            b, e, t = market(w)
            boxes += b
            encoded += e
            bits += t
            trials += rounding(w)
    print(f"Nonnegative matrices: {markets}, ordered endpoint boxes: {boxes}.")
    print(f"Event spectra: {encoded}, probe bits: {bits}, subunit plans: {trials}.")
    print(f"Weighted realizations with row errors: {replicated()}.")
    print("PASS")


if __name__ == "__main__":
    main()
