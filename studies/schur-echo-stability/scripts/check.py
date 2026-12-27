"""Compare the cap formula with independent dense Toeplitz solves over Q."""

from fractions import Fraction as F
from random import Random


def pairing(m, p, q):
    return sum(x * y * m[abs(i - j)]
               for i, x in enumerate(p) for j, y in enumerate(q))


def synthesize(parameters):
    """Use the constant orthogonality equation of each monic polynomial."""
    moments = [F(1)]
    p = [F(1)]
    for a in parameters:
        shifted, reversed_p = [F(0)] + p, p[::-1] + [F(0)]
        p = [u + a * v for u, v in zip(shifted, reversed_p)]
        moments.append(-sum(c * m for c, m in zip(p[:-1], moments)))
    return moments


def solve(m, rhs):
    """Gauss-Jordan elimination. Positive leading minors ensure nonzero pivots."""
    n = len(rhs)
    rows = [[m[abs(i - j)] for j in range(n)] + [rhs[i]] for i in range(n)]
    for i in range(n):
        pivot = rows[i][i]
        assert pivot > 0
        rows[i] = [x / pivot for x in rows[i]]
        for k in range(n):
            if k != i:
                rows[k] = [x - rows[k][i] * y for x, y in zip(rows[k], rows[i])]
    return [row[-1] for row in rows]


def monic(m, degree):
    rhs = [-m[degree - j] for j in range(degree)]
    return solve(m, rhs) + [F(1)]


def slope(m, w, p):
    # Differentiate the monic normal equations, keeping the leading term fixed.
    rhs = [-sum(x * w[abs(i - j)] for i, x in enumerate(p))
           for j in range(len(p) - 1)]
    return -solve(m, rhs)[0]


def checks():
    rng = Random(1983)
    cases = 0
    for n in range(1, 8):
        for trial in range(8):
            caps = [F(rng.randint(1, 8), 10) for _ in range(n)]
            w = [F(0)] + [F(rng.randint(0, 4), 4) for _ in range(n)]
            if trial == 0:
                w = [F(0)] * n + [F(1)]
            corner = synthesize(caps)
            a = [c * F(rng.randint(-5, 5), 5) for c in caps]
            b = [c * F(rng.randint(-5, 5), 5) for c in caps]
            u, v = synthesize(a), synthesize(b)
            delta = [y - x for x, y in zip(u, v)]
            prev, innovation = [F(1)], F(1)
            for j in range(n):
                p = monic(corner, j + 1)
                assert p[0] == caps[j]
                assert monic(u, j + 1)[0] == a[j]
                assert monic(v, j + 1)[0] == b[j]
                assert slope(corner, w, p) == pairing(w, p, prev[::-1]) / innovation
                assert abs(a[j] - b[j]) * innovation <= pairing(
                    list(map(abs, delta)), p, prev[::-1])
                prev = p
                innovation *= 1 - caps[j] ** 2
                cases += 1
    print(f"Checked {cases} exact rational cases through order {n - 1}.")


if __name__ == "__main__":
    checks()
