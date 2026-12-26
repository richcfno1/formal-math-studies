"""Exact checks in unnormalized counts. Python 3.10+, standard library only.

The oracle matches individuals across the two assignment arms by permutations.
It uses no cut, fill, or variable elimination from the proposed formula.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from random import Random

BITS = tuple(product((0, 1), repeat=2))


def prefix(p):
    t = [0]
    for a in p:
        t.append(t[-1] + a)
    return t


def eliminate(rows):
    """Rows are (a,b,c,t), interpreted as ax+by <= c+tz."""
    neg = [r for r in rows if r[0] < 0]
    pos = [r for r in rows if r[0] > 0]
    out = {(b, 0, c, t) for a, b, c, t in rows if a == 0}
    for a, b, c, t in neg:
        for A, B, C, T in pos:
            out.add((A*b-a*B, 0, A*c-a*C, A*t-a*T))
    return out


def back(rows, y, z):
    x = max(Q(c + t*z - b*y, a) for a, b, c, t in rows if a < 0)
    assert all(a*x+b*y <= c+t*z for a, b, c, t in rows)
    return x


def early(p, z):
    assert 0 <= z <= sum(p)
    out = []
    for v in p:
        out.append(min(v, z))
        z -= out[-1]
    return out


def late(p, z):
    return early(p[::-1], z)[::-1]


def rotate(p, q, d):
    a, b = prefix(p), prefix(q)
    assert min(p+q) >= 0 and a[-1] == b[-1]
    h = max(b[v] - a[i] for i, v in enumerate(d))
    k = range(len(d))
    return [[sum(max(0, min(a[i+1], b[j+1]+t) - max(a[i], b[j]+t))
                 for t in (-h, a[-1]-h)) for j in k] for i in k]


def observe(w):
    c, f, n, a = w
    k = range(len(c))
    return ([sum(c[i])+sum(n[i]) for i in k],
            [sum(f[i])+sum(n[i]) for i in k],
            [sum(c[i][j]+a[i][j] for i in k) for j in k],
            [sum(f[i][j]+a[i][j] for i in k) for j in k])


def audit(w, data, d, lo, hi, value):
    k = range(len(d))
    assert all(t[i][j] >= 0 for t in w for i in k for j in k)
    assert observe(w) == data
    assert lo <= sum(map(sum, w[1])) <= hi
    assert sum(t[i][j] for t in w for i in k for j in k if j < d[i]) == value


def lower(data, d, lo, hi):
    R, r, S, s = data
    K = len(d)
    assert all(len(p) == K and min(p) >= 0 for p in data)
    assert list(d) == sorted(d) and 0 <= d[0] <= d[-1] <= K
    T, P, Qs = sum(R)+sum(s), sum(r), sum(s)
    assert T == sum(r)+sum(S)
    u, v = list(map(min, R, r)), list(map(min, S, s))
    if max(lo, P-sum(u), Qs-sum(v)) > min(hi, P, Qs):
        return None
    m, b = sum(h < K for h in d), d[0]
    U, V = prefix(u), prefix(v)
    X, E = U[m], U[-1]-U[m]
    G, Y = V[b], V[-1]-V[b]

    def offsets(p, q):
        a, c = prefix(p), prefix(q)
        return {(i, j): max(-a[min(t, m)] - (c[-1]-c[h])
                            + i*(U[min(t, m)]-X) + j*(V[b]-V[h])
                            for t, h in enumerate(d)) for i, j in BITS}

    C, F = offsets(R, S), offsets(r, s)
    rows = [(0, 0, hi-lo, 0), (-1, 0, 0, 0), (1, 0, X, 0),
            (0, -1, 0, 0), (0, 1, Y, 0), (-1, 0, hi+E-P, 0),
            (1, 0, P-lo, 0), (0, -1, hi+G-Qs, 0), (0, 1, Qs-lo, 0),
            (-1, 1, Qs-P+E, 0), (1, -1, P-Qs+G, 0)]
    rows.extend((i+k-1, j+l-1, -T-C[i, j]-F[k, l], 1)
                for (i, j), (k, l) in product(BITS, repeat=2))
    step = eliminate(rows)
    end = eliminate(step)
    assert all(a == b == 0 and t >= 0 and (t or c >= 0) for a, b, c, t in end)
    z = max([0] + [Q(-c, t) for _, _, c, t in end if t])
    y = back(step, 0, z)
    x = back(rows, y, z)
    f = max(lo, P-x-E, Qs-y-G)
    N = late(u[:m], x) + late(u[m:], P-f-x)
    A = early(v[:b], Qs-f-y) + early(v[b:], y)
    k = range(K)
    w = [rotate([p[i]-N[i] for i in k], [q[i]-A[i] for i in k], d)
         for p, q in ((R, S), (r, s))]
    w.append([[N[i] if j == K-1 else 0 for j in k] for i in k])
    w.append([[A[j] if i == 0 else 0 for j in k] for i in k])
    audit(w, data, d, lo, hi, z)
    return z, w


def bounds(data, d, lo, hi):
    R, r, S, s = data
    c = lower(data, d, lo, hi)
    rev = [sum(t <= j for t in d) for j in range(len(d))]
    u = lower((S, s, R, r), rev, lo, hi)
    if c is None:
        assert u is None
        return None
    a, (C, F, N, A) = u
    high = sum(R)+sum(s)-a
    w = [list(map(list, zip(*t))) for t in (C, F, A, N)]
    audit(w, data, d, lo, hi, high)
    assert c[0] <= high
    return c[0], high


def oracle(data, d):
    """Enumerate vertices before imposing a share window.

    Observed bins split into unit individuals on both sides. Each compatible
    permutation has a lowest and a highest loss over the missing outcomes.
    """
    R, r, S, s = data

    def units(control, treated):
        return [(a, i) for a, p in enumerate((control, treated))
                for i, n in enumerate(p) for _ in range(n)]

    left, right = units(R, s), units(r, S)
    hull = set()
    K = len(d)
    for perm in permutations(right):
        f = low = high = 0
        for (a, i), (b, j) in zip(left, perm):
            if a == b and i != j:
                break
            if a == b:
                costs = [j < d[t] if a else t < d[i] for t in range(K)]
                low += min(costs)
                high += max(costs)
            else:
                f += a
                loss = i < d[j] if a else j < d[i]
                low += loss
                high += loss
        else:
            hull.update(((f, low), (f, high)))
    return hull


def restrict(hull, lo, hi):
    if lo > hi:
        return None
    z = [v for f, v in hull if lo <= f <= hi]
    for (f, v), (g, w) in product(hull, repeat=2):
        for t in (lo, hi):
            if f < t < g:
                z.append(v + Q((w-v)*(t-f), g-f))
    return (min(z), max(z)) if z else None


def sample(rng, K, T):
    w = [[[0]*K for _ in range(K)] for _ in range(4)]
    for _ in range(T):
        w[rng.randrange(4)][rng.randrange(K)][rng.randrange(K)] += 1
    return observe(w)


def main():
    rng = Random(812716)
    count = 0

    def compare(data, d, windows):
        nonlocal count
        hull = oracle(data, d)
        for lo, hi in windows:
            ans, ref = bounds(data, d, lo, hi), restrict(hull, lo, hi)
            assert ans == ref, (data, d, lo, hi, ans, ref)
            count += 1

    for K in (1, 2, 3):
        for _ in range(5):
            data = sample(rng, K, 5)
            for d in combinations_with_replacement(range(K+1), K):
                compare(data, d, [(0, 5), (0, 0), (Q(1, 2), Q(7, 2)),
                                  (Q(3, 2), Q(3, 2)), (2, 1)])
    for K in range(1, 18):
        for t in range(6):
            data = sample(rng, K, 6 + t % 2)
            d = sorted(rng.randrange(K+1) for _ in range(K))
            compare(data, d, [(0, 7), (0, 0), (Q(1, 3), Q(8, 3))])
    compare(([2, 0], [0, 2], [0, 0], [0, 0]), (0, 1), [(0, 2)])
    for t in range(7):
        f = Q(t, 3)
        data = ([0, 2], [0, 2], [2, 0], [2, 0])
        compare(data, [0, 1], [(f, f)])
        assert bounds(data, [0, 1], f, f) == (2*f, 4)
    print(count, "exact comparisons with the permutation oracle passed")
    data = ([4, 0, 2], [3, 1, 2], [3, 4, 0], [4, 3, 0])
    for j in range(2, 13):
        t = Q(j, 2)
        assert bounds(data, [0, 1, 2], t, t) == (max(2-t, 0, 2*t-8), min(9, 12-t))
    assert bounds(data, [0, 1, 2], 0, 13) == (0, 9)
    assert bounds(data, [1, 2, 3], 0, 13) == (6, 13)
    assert bounds(data, [0, 3, 3], 0, 13) == (3, 9)
    print("Worked example passed")
    # No-defier specialization. At K=4 these are the cut expressions
    # displayed for theta by https://github.com/sachsmc/ordinal-bounds.
    for K in range(1, 13):
        for _ in range(10):
            C, N, A = [[rng.randrange(4) for _ in range(K)] for _ in range(3)]
            treated = [0]*K
            for _ in range(sum(C)):
                treated[rng.randrange(K)] += 1
            R = [x+y for x, y in zip(C, N)]
            S = [x+y for x, y in zip(treated, A)]
            data = R, N, S, A
            T = sum(R) + sum(A)
            low, high = bounds(data, range(1, K+1), 0, 0)
            p, q = prefix(C), prefix(treated)
            assert T-high == max(x-y for x, y in zip(p, q))
            assert T-low == T-N[-1]-A[0]-max(q[i+1]-p[i] for i in range(K))
    print("120 no-defier strict-benefit comparisons passed")
    for K in (8, 19, 64):
        data = sample(rng, K, 500)
        for d in (list(range(K)), list(range(1, K+1)),
                  sorted(rng.randrange(K+1) for _ in range(K))):
            assert bounds(data, d, 0, 500) is not None
    print("Both lifted witnesses checked for 9 larger problems through K = 64")


if __name__ == "__main__":
    main()
