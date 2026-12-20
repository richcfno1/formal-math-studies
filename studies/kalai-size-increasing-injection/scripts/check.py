"""Optional exact check by size, from the two rules. Python 3.10+, no packages.

This is separate from the Lean proof. Each row is a six-bit integer. For
each of the 64 diagonals we enumerate the permitted rows, multiplying their
size generating polynomials to count boards with each total size.
"""
from math import comb

N = 6
FULL = (1 << N) - 1
CELLS = N * N
INDICES = range(N)


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def counts(strict, forbidden=None):
    out = [0] * (CELLS + 1)
    for D in range(1 << N):
        board = [1]
        for i in INDICES:
            row = [0] * (N + 1)
            diag = 1 << i
            for R in range(1 << N):
                if (R & diag) != (D & diag):
                    continue
                if R == (FULL ^ diag):  # Rule P fails in row i
                    continue
                if strict and D & diag and R & D != D:  # Rule Q fails
                    continue
                if forbidden is not None and forbidden[0] == i and R & (1 << forbidden[1]):
                    continue
                row[R.bit_count()] += 1
            board = multiply(board, row)
        out = [x + y for x, y in zip(out, board)]
    return out


def families(forbidden=None):
    loose, strict = counts(False, forbidden), counts(True, forbidden)
    return strict, loose[:N + 1] + strict[N + 1:]


def earlier_example():
    # Edgington's example on five cyclically ordered points.
    F = {frozenset(), frozenset(range(5))}
    for length in (2, 3, 4):
        F.update(frozenset((i + j) % 5 for j in range(length)) for i in range(5))
    assert len(F) == 17 and all(A | B in F for A in F for B in F)
    for x in range(5):
        a = [sum(x not in A and len(A) >= r for A in F) for r in range(6)]
        b = [sum(x in A and len(A) > r for A in F) for r in range(6)]
        assert a == [7, 6, 6, 3, 1, 0] and b == [10, 10, 8, 5, 1, 0]
        assert all(u <= v for u, v in zip(a, b))
    print("Five-point example passes all size thresholds for all x.")


def main():
    earlier_example()
    H, G = families()
    assert sum(H) == 10_239_377_346
    bound = sum(comb(CELLS, j) for j in range(N + 1))
    assert 0 < sum(G) - sum(H) <= bound == 2_391_496
    print(f"|H| = {sum(H):,}, |G| = |F| = {sum(G):,}, added = {sum(G)-sum(H):,}")
    print("x       k    G with x, <= k    G without x, < k     gap       F with x")
    for i in INDICES:
        for j in INDICES:
            h, g = families((i, j))
            k = N if i == j else CELLS
            with_x = sum(G[:k+1]) - sum(g[:k+1])
            without_x = sum(g[:k])
            gap = with_x - without_x
            if i == j:
                assert gap == 1 and 2 * sum(g) > sum(G)
            else:
                assert sum(h) == 5_099_040_720 and gap >= 38_904_410
            print(f"({i},{j}) {k:3} {with_x:17,} {without_x:18,} {gap:11,} {sum(g):15,}")
    print("All 36 points obstructed.")


if __name__ == "__main__":
    main()
