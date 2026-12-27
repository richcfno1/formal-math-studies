"""Independent exact rank checks on finite masks. Python 3 standard library."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def rank(rows):
    basis = {}
    for raw in rows:
        row = list(map(Q, raw))
        for j in range(len(row)):
            a = row[j]
            if not a:
                continue
            if j not in basis:
                basis[j] = [x / a for x in row]
                break
            row = [x - a*y for x, y in zip(row, basis[j])]
    return len(basis)


def projection(S, bundle, N):
    rows = []
    for slope, gain, depth in bundle:
        for label in {y - t*slope for t, y in S}:
            data = [[Q(y-t*slope == label and t == k) for t, y in S] for k in range(N+1)]
            for _ in range(depth):
                for t in range(1, N+1):
                    data[t] = [x + gain*y for x, y in zip(data[t], data[t-1])]
                rows.append(data[N])
    return rows


def erode(S, bundle):
    A = set(S)
    for slope, _, depth in bundle:
        for _ in range(depth):
            A = {(n, y) for n, y in A if (n+1, y+slope) in A}
    return A


def run():
    rng = Random(826)
    checked = ambiguous = 0
    sensors = [(-1, Q(1)), (0, Q(1)), (0, Q(-2)), (1, Q(1, 2)), (2, Q(2))]
    for N, M in product(range(2, 7), range(2, 8)):
        for case in range(14):
            S = sorted((n, y) for n in range(N+1) for y in range(M)
                       if case % 3 == 0 or n+y <= N+M-3 and 2*y-n >= -3)
            bundle = [(s, a, rng.randint(1, 2))
                      for s, a in rng.sample(sensors, rng.randint(1, 3))]
            P = projection(S, bundle, N)
            core = erode(S, bundle)
            assert len(S) - rank(P) == len(core)
            unit = [[int(x == p) for x in S] for p in core]
            assert rank(P + unit) == len(S)
            checked += 1
            ambiguous += bool(core)
    print(f"{checked} masks and packets, {ambiguous} with ambiguity")
    S = [(0, 0), (2, 0)]
    packet = [(0, Q(2), 1)]
    assert len(S) - rank(projection(S, packet, 2)) == 1 and not erode(S, packet)
    print("Disconnected line counterexample verified")


if __name__ == "__main__":
    run()
