"""Exact observation ranks and a separate floating-point path test."""
from fractions import Fraction as F
from itertools import combinations
from math import exp, isclose, log, log1p
from random import Random

rng = Random(59170)


def reduction(rows, n):
    """Eliminate the first n columns, including any right hand side in row operations."""
    pivot = 0
    rows = [list(map(F, r)) for r in rows]
    for j in range(n):
        i = next((i for i in range(pivot, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[pivot], rows[i] = rows[i], rows[pivot]
        b = rows[pivot] = [x / rows[pivot][j] for x in rows[pivot]]
        for i, a in enumerate(rows):
            if i != pivot and a[j]:
                rows[i] = [x - a[j] * y for x, y in zip(a, b)]
        pivot += 1
    return pivot, rows


def mv(a, x):
    return [sum(t * v for t, v in zip(row, x)) for row in a]


def shadows(a, c, ds):
    n = len(c)
    q = []
    for d in ds:
        rows = [[(j == k) - d*t for k, t in enumerate(row)] + [c[j]]
                for j, row in enumerate(a)]
        r, out = reduction(rows, n)
        assert r == n
        q.append([line[-1] for line in out])
    return q


def shares(c, q):
    w = [[t / (v - t) for t, v in zip(c, line)] for line in q]
    r = [1 / (1 + sum(col)) for col in zip(*w)]
    x = [[u*v for u, v in zip(r, line)] for line in w]
    for i, line in enumerate(x):
        assert all(t*(1+u/w) == z for t, u, w, z in zip(c, r, line, q[i]))
    return x, r


def freedom(c, q, anchors, sensor=None, second=None):
    # Direct inverse in unknown technology and reciprocal discounts
    n = len(c)
    rows = []
    for i, line in enumerate(q):
        for j in range(n):
            row = [0] * (n*n + len(q))
            row[j*n:(j+1)*n] = line
            row[n*n+i] = c[j] - line[j]
            rows.append(row)
    if sensor is not None:
        for j in range(n):
            row = [0] * (n*n + len(q))
            row[j*n:(j+1)*n] = sensor
            rows.append(row)
    if second is not None:
        w, v = second
        for j in range(n):
            row = [0] * (n*n + len(q))
            row[j*n:(j+1)*n] = v
            row[n*n] = w[j] - v[j]
            rows.append(row)
    for i in anchors:
        row = [0] * (n*n + len(q))
        row[n*n+i] = 1
        rows.append(row)
    dim = n*n + len(q)
    return dim - reduction(rows, dim)[0]


def test(n, mode):
    a = [[F(rng.randrange(1, 8), 9*n) for _ in range(n)] for _ in range(n)]
    c = [F(rng.randrange(1, 8)) for _ in range(n)]
    if mode == 1:
        a[-1] = a[0]
    if mode == 2:
        a = [[F(1, 2*n) for _ in range(n)] for _ in range(n)]
        c = [F(1)] * n
    orbit = [c]
    for _ in range(n-1):
        orbit.append(mv(a, orbit[-1]))
    cyclic = reduction(orbit, n)[0] == n
    null = n - reduction(a, n)[0]
    ds = [F(i+1, n+3) for i in range(n+2)]
    q = shadows(a, c, ds)
    x, _ = shares(c, q)
    for low, high in zip(x, x[1:]):
        assert all(v < u for u, v in zip(low, high))
    count = 0
    for m in range(1, n+3):
        for k in sorted({0, 1, min(2, m), m}):
            for anchors in combinations(range(m), k):
                got = freedom(c, q[:m], anchors)
                if cyclic:
                    expected = (n*(n-m)+m-k if m <= n else max(0, 1+null-k))
                    assert got == expected
                else:
                    assert got > 0
                count += 1
    if cyclic and null:
        # Equal first and last rows, so f extracts their normalized difference.
        f = [F(j == 0) - F(j == n-1) for j in range(n)]
        f = [v/(c[0]-c[-1]) for v in f]
        t = F(1, 10000)
        b = [[(1-ds[0]*t)*v + t*((j == k)-c[j]*f[k])
              for k, v in enumerate(row)] for j, row in enumerate(a)]
        assert all(min(row) > 0 and sum(row) < 1 for row in b)
        ys = [d / (1+t*(d-ds[0])) for d in ds]
        assert ys[0] == ds[0] and ys[-1] != ds[-1]
        assert q == shadows(b, c, ys)
    return count, int(cyclic and null > 0)


def identified_examples():
    pool = [[F(1, 4)]*2]*2
    blend = [[F(1 + (i == j), 4) for i in range(2)] for j in range(2)]
    c = [F(1), F(2)]
    ds = [F(1, 4), F(1, 2), F(3, 4)]
    q = shadows(pool, c, ds)
    assert freedom(c, q, []) == 2
    assert freedom(c, q, [0]) == freedom(c, q, [0, 0]) == 1
    assert freedom(c, q, [0, 1]) == 0
    assert freedom(c, q, [0], sensor=q[0]) == 1
    assert freedom(c, q, [0], sensor=[0, 1]) == 0
    # For two stocks, both directions of the singular pencil take any
    # single output vector into the same one-dimensional space.
    assert freedom(c, q, [], sensor=[0, 1]) == 1
    w = c[::-1]
    assert freedom(c, q, [0], second=(w, shadows(pool, w, ds)[0])) == 0
    assert freedom(c, shadows(blend, c, ds), [0]) == 0
    assert freedom(c, shadows(blend, c, ds), []) == 1
    flat = [F(1), F(1)]
    assert freedom(flat, shadows(pool, flat, ds), [0, 1, 2]) == 2
    ds = [ds[0], ds[0], *ds[1:]]
    repeated = shadows(pool, c, ds)
    assert freedom(c, repeated, [0, 1]) == 1
    assert freedom(c, repeated, [0, 2]) == 0


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


def path_case(case):
    # The first player deviates. Compare log states from their actual recursions.
    n = 3
    a = [[F(2, 9), F(1, 6), F(1, 9)], [F(2, 9), F(1, 9), F(2, 9)],
         [F(1, 5), F(1, 10), F(3, 10)]]
    weights = [F(1), F(3), F(2)]
    ds = [F(7, 10), F(3, 5), F(1, 3), F(1, 2)]
    shadow = shadows(a, weights, ds)
    shares0, reserve = shares(weights, shadow)
    q = list(map(float, shadow[0]))
    x = list(map(float, shares0[0]))
    r = list(map(float, reserve))
    b = [u+v for u, v in zip(x, r)]
    c = list(map(float, weights))
    at = [list(map(float, col)) for col in zip(*a)]
    g = [0.9, -0.2, 0.4]
    u = [0.05, -0.5, 0.31]
    z = u.copy()
    d = float(ds[0])
    tangent = [0.] * n
    regret = 0.
    lower = 0.
    weight = 1.
    for t in range(160):
        lx, lr = [], []
        for j in range(n):
            if case in (0, 1):
                # Tiny shares or reserves. Keep their logs even after underflow.
                tiny = -float(3**(t+1))
                huge = log1p(-exp(tiny))
                ly, ls = (tiny, huge) if case else (huge, tiny)
                lx.append(log(b[j]) + ly)
                lr.append(log(b[j]) + ls)
            elif case == 2 and t != 40:
                lx.append(log(x[j]))
                lr.append(log(r[j]))
            else:
                y = b[j] * rng.uniform(0.001, 0.999)
                lx.append(log(y))
                lr.append(log(b[j]-y))
        delta = dot(c, [u[j]+log(x[j])-z[j]-lx[j] for j in range(n)])
        previous = dot(q, tangent)
        tangent = mv(at, [tangent[j]+exp(lr[j])/r[j]-1 for j in range(n)])
        slack = delta + previous - d*dot(q, tangent)
        assert slack >= -1e-10
        regret += weight * delta
        lower += weight * slack
        weight *= d
        assert isclose(regret, lower+weight*dot(q, tangent), rel_tol=1e-10, abs_tol=1e-10)
        u = [p+h for p, h in zip(g, mv(at, [u[j]+log(r[j]) for j in range(n)]))]
        z = [p+h for p, h in zip(g, mv(at, [z[j]+lr[j] for j in range(n)]))]
    assert regret > 0


if __name__ == "__main__":
    results = [test(n, mode) for n in range(1, 6) for mode in range(3 if n > 1 else 1)]
    print("Panels:", len(results), "rank checks:", sum(v for v, _ in results),
          "singular matched paths:", sum(k for _, k in results))
    identified_examples()
    for case in range(64):
        path_case(case)
    print("Sensor, duplicate-type and reweighting checks passed")
    print("Discounted prefix checks:", 64*160)
