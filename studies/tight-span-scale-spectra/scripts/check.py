"""Exact small tests of trimmed-tree spectra and general label certificates."""
from fractions import Fraction as Q
from itertools import permutations, product, combinations


def caterpillar(scales):
    H = max(scales, default=1)
    sites = [4*H*i + b*t for i, t in enumerate(scales) for b in (0, 1)] or [0]
    leaves = [x for x in sites for _ in range(2)]
    def dist(i, j):
        return 0 if i == j else 2*H + abs(leaves[i]-leaves[j])
    found = set()
    for a, b, c, d in permutations(range(len(leaves)), 4):
        u, v = dist(a, c)+dist(b, d), dist(a, d)+dist(b, c)
        if u != v:
            continue
        s = (u-dist(a, b)-dist(c, d))/2
        if s <= 0:
            continue
        def offset(i, j, k):
            return (dist(i, j) + dist(i, k) - dist(j, k))/2 - s
        if min(offset(a, b, c), offset(b, a, c),
               offset(c, d, a), offset(d, c, a)) >= 0:
            found.add(s)
    assert found == set(scales), (found, scales)


def label_test(D, Y):
    # Only unordered nontrivial demands, each represented in both orientations.
    pairs = [(a, b) for i, j in combinations(range(len(Y)), 2)
             for a, b in ((i, j), (j, i))]
    n = len(pairs)
    for x in product(range(len(D)), repeat=n):
        cap = [D[x[i]][x[i^1]]-Y[a][b] for i, (a, b) in enumerate(pairs)]
        if min(cap) < 0:
            continue
        # Twice the reduced edge weights. No floating point.
        M = [[2*(D[x[i]][x[j^1]]-Y[pairs[i][0]][pairs[j^1][0]])
              - cap[i] - cap[j] for j in range(n)] for i in range(n)]
        for k in range(n):
            for i in range(n):
                for j in range(n):
                    M[i][j] = max(M[i][j], M[i][k]+M[k][j])
        if max(M[i][i] for i in range(n)) <= 0:
            return True
    return False


def main():
    values = [Q(1, 3), Q(3, 5), Q(2), Q(7, 2), Q(4)]
    for n in range(5):
        for subset in combinations(values, n):
            caterpillar(subset)
    tested = 0
    for n in (2, 3):
        D = [[2*int(i != j) for j in range(n)] for i in range(n)]
        for a, b, c in product(range(4), repeat=3):
            if 2*max(a, b, c) > a+b+c:
                continue
            Y = [[0, a, b], [a, 0, c], [b, c, 0]]
            # Three points in an interval or a unit tripod.
            arms = [a+b-c, b+c-a, a+c-b]
            if min(arms) == 0:
                fits = max(a, b, c) <= 2
            else:
                fits = n == 3 and max(arms) <= 2
            assert label_test(D, Y) == fits, (n, Y)
            tested += 1
    print("31 caterpillar spectra and", tested, "triangle embedding tests passed")


if __name__ == "__main__":
    main()
