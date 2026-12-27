"""Independent finite tests of the geometric criterion. Uses exact fractions."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def solve(rows):
    """Solve a nonsingular square linear system given augmented rows."""
    for i in range(len(rows)):
        j = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if j is None:
            return None
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(len(rows)):
            if i != j:
                rows[j] = [x - rows[j][i] * y for x, y in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def norm2(x):
    return dot(x, x)


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def dual(v, r):
    """Enumerate stationary points of all affinely independent faces."""
    a = [norm2(x)-u*u for x, u in zip(v, r)]
    idx = range(4)
    valid = []
    for size in range(1, 5):
        for face in combinations(idx, size):
            rows = [[2*dot(v[i], v[j]) for j in face] + [F(1), a[i]] for i in face]
            rows.append([F(1)] * size + [F(0), F(1)])
            solution = solve(rows)
            if solution is None or min(solution[:-1]) < 0:
                continue
            w = [F(0)] * 4
            for j, x in zip(face, solution):
                w[j] = x
            y = tuple(dot(col, w) for col in zip(*v))
            value = dot(w, a) - norm2(y)
            dist = [norm2(minus(v[i], y))-r[i]**2 for i in idx]
            assert dot(w, dist) == value
            if max(dist) == value:
                valid.append((y, value))
    assert valid and len(set(valid)) == 1
    return valid[0]


def check_tables():
    rng = Random(6117)
    counts = [0, 0]
    signs = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
    for j in range(400):
        mass = [rng.randrange(1, 13) for _ in range(4)]
        if j % 7 == 0:
            mass[0] = 0
        r = tuple(F(x, sum(mass)) for x in mass)
        v = [tuple(F(rng.randrange(-5, 6), 12+j%80) for _ in range(3)) for _ in range(4)]
        if j % 5 == 0:
            v[-1] = v[0]
        center, value = dual(v, r)
        counts[value <= 0] += 1
        if value > 0:
            continue
        # Positive and negative outcomes are two affine effects.
        table = []
        for i, eps in product(range(4), (1, -1)):
            p = r[i]/2
            y = tuple(eps*u/2 for u in minus(v[i], center))
            assert norm2(y) <= p*p
            table.append((tuple(eps*x for x in signs[i]), p, y))
        assert sum(p for _, p, _ in table) == 1
        for k in range(3):
            assert sum(s[k]*p for s, p, y in table) == 0
            assert sum(y[k] for _, p, y in table) == 0
            for h in range(3):
                assert sum(s[k]*y[h] for s, p, y in table) == sum(
                    signs[i][k]*v[i][h] for i in range(4))
    assert min(counts) > 0
    print("Infeasible and feasible tables", counts)


def check_rates():
    for weak, n in enumerate((2, 4)):
        left = [(1, 0), (-1, 0)] if weak else [(0, -1)]*2
        v = left + [(F(3, 5), F(4, 5)), (-F(3, 5), F(4, 5))]
        b = left + ([(F(5, 3), 0), (-F(5, 3), 0)] if weak
                    else [(F(1, 3), 1), (-F(1, 3), 1)])
        assert all(sum(col) == 0 for col in zip(*b))
        assert dual(v, [F(1)]*4) == ((0, 0), 0)
        assert all(norm2(x) == 1 for x in v) and sum(y for x, y in v) != 0
        for k in range(401):
            z = F(k, 800)
            t, s = z/2, 1-z**n
            for i, eps in product(range(4), (1, -1)):
                x = s*v[i][0] + eps*t*b[i][0]
                y = s*v[i][1] - weak*z*z + eps*t*b[i][1]
                assert x*x+y*y <= (1+eps*t)**2
            assert (t/4)**n == (1-s)/8**n
    print("802 rational perturbations checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_tables()
    check_rates()
