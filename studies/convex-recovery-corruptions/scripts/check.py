"""Independent exact checks for finite profiles. No proof inputs."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from random import Random


def interval(D, u, v):
    # Positive set of D*a*(1-a) - u*(1-a) - v*a.
    if not D:
        return None
    mid = (D + u - v) / (2*D)
    rad2 = mid*mid - u/D
    return (mid, rad2) if 0 < mid < 1 and rad2 > 0 else None


def before(p, q):
    # Exact test for right endpoint of p <= left endpoint of q.
    if p is None or q is None:
        return True
    z, u = p
    t, v = q
    d = (t-z)**2 - u - v
    return t >= z and d >= 0 and d*d >= 4*u*v


def split_test(x, w, k):
    arcs = {(i, j): interval(x[j]-x[i], w[i], w[j])
            for i in range(k) for j in range(k, len(x))}
    single = any(I is None for I in arcs.values())
    full = any(before(p, q) for p in arcs.values() for q in arcs.values())
    short = any(before(p, q) for (i, j), p in arcs.items()
                for (l, r), q in arcs.items() if i == l or j == r)
    assert full == short
    if full:
        for a in (F(i, 16) for i in range(1, 16)):
            assert max(x[i] + w[i]/a for i in range(k)) >= min(
                x[j] - w[j]/(1-a) for j in range(k, len(x)))
    return short, single


def heterogeneous():
    x = [F(0), F(175, 401), F(1)]
    w = [F(100, 401), F(25, 401), F(100, 401)]
    assert split_test(x, w, 1) == (True, True)
    assert split_test(x, w, 2) == (True, False)
    cases = hard = 0
    for n in range(3, 6):
        x = [F(0), F(175, 401), F(1)] if n == 3 else [F(i, n-1) for i in range(n)]
        for w in product([F(i, 401) for i in (0, 25, 75, 100)], repeat=n):
            for k in range(1, n):
                good, single = split_test(x, w, k)
                hard += good and not single
                cases += 1
    print(cases, "heterogeneous cuts,", hard, "need two edges")


def local_bound(x, d, t, S):
    # Candidate upper bounds from one Lipschitz constraint or a chord.
    values = [d[i]+abs(x[i]-t) for i in S]
    for i, j in combinations(S, 2):
        if x[i] <= t <= x[j] and x[i] < x[j]:
            u, v = t-x[i], x[j]-t
            values.append((u*v + v*d[i] + u*d[j])/(u+v))
    return min(values)


def ambiguity():
    rng = Random(411)
    cases = 0
    for n in range(1, 9):
        for trial in range(25):
            x = sorted(F(rng.randrange(19), 18) for i in range(n))
            d = [F(rng.randrange(10), 37) for i in range(n)]
            t = F(rng.randrange(19), 18)
            u = rng.randrange(n)
            v = rng.randrange((n-1-u)//2+1)
            k = u+2*v
            upper = max(local_bound(x, d, t, S)
                        for S in combinations(range(n), n-k))
            alpha = [di+max(xi-t, F(0)) for xi, di in zip(x, d)]
            beta = [t-xi for xi in x]
            angles = {F(0), F(1)}
            for i, j in combinations(range(n), 2):
                if beta[i] != beta[j]:
                    a = (alpha[j]-alpha[i])/(beta[i]-beta[j])
                    if 0 <= a <= 1:
                        angles.add(a)
            val, a = max((sorted(A+B*a for A, B in zip(alpha, beta))[k], a)
                         for a in angles)
            assert upper == val

            def g(z):
                return abs(z-t)

            def f(z):
                return max(g(z), 2*val+(2*a-1)*(z-t))

            assert f(t)-g(t) == 2*upper
            points = sorted(set([*x, t, F(0), F(1)]))
            for fun in (f, g):
                slopes = [(fun(b)-fun(a))/(b-a) for a, b in zip(points, points[1:])]
                assert [-1, *slopes, 1] == sorted([-1, *slopes, 1])
            order = sorted(range(n), key=lambda i: alpha[i]+beta[i]*a)
            y = [(f(z)+g(z))/2 for z in x]
            for i in order[u:u+v]:
                y[i] = g(x[i])
            for i in order[u+v:k]:
                y[i] = f(x[i])
            for fun in (f, g):
                assert sum(abs(y[i]-fun(x[i])) > d[i] for i in order[u:]) <= v
            cases += 1
    print(cases, "pointwise ambiguity witnesses and matching chord bounds")


def fixed(x, h):
    m = len(x)
    return max([x[h-1], 1-x[m-h]] +
               [(x[i+h]-x[i])/4 for i in range(m-h)])


def erase():
    cases = 0
    for m in range(1, 8):
        for x in combinations_with_replacement([F(i, 4) for i in range(5)], m):
            for h in range(1, m+1):
                assert max(fixed(y, 1) for y in combinations(x, m+1-h)) == fixed(x, h)
                cases += 1
    print(cases, "ordered grids and fault budgets verified by deletion")


def radius(m, h, t):
    q, w = divmod(m, h)
    return max((h-1)*t, h*t/4, (1+(h-w-1)*t)/(4*q-2))


def bounds(m, h, t, R):
    L = 1-(m-1)*t
    A = R-(h-1)*t
    B = 4*R-h*t
    up = [i*t + min(L, A + (i//h)*B) for i in range(m)]
    low = [1-v for v in up[::-1]]
    fee = [[(i-j)*t + ((max(i-j, 0)+h-1)//h)*B for j in range(m)]
           for i in range(m)]
    return low, up, fee


def valid(x, h, t, R):
    return (0 <= x[0] and x[-1] <= 1 and fixed(x, h) <= R and
            all(b-a >= t for a, b in zip(x, x[1:])))


def distance(y, bounds):
    low, up, fee = bounds
    return max(max(lo-v, v-hi, max((v-w-f)/2 for w, f in zip(y, row)))
               for v, lo, hi, row in zip(y, low, up, fee))


def repair(y, eps, bounds):
    low, up, fee = bounds
    return [min(min(v+eps, hi)+f for v, hi, f in zip(y, up, row)) for row in fee]


def geometry():
    rng = Random(128)
    cases = checks = 0
    for m in range(1, 14):
        for h in range(1, m+1):
            q = m//h
            b = F(1, 4*q-2)
            for f in (0, 1, 3, 5):
                t = F(f, 5*max(m-1, 1))
                r = radius(m, h, t)
                base = bounds(m, h, t, r)
                low, up, fee = base
                for x in low, up:
                    assert valid(x, h, t, r) and fixed(x, h) == r
                y = [F(rng.randint(-10, 40), 30) for _ in range(m)]
                eps = distance(y, base)
                z = repair(y, eps, base)
                assert valid(z, h, t, r) and max(abs(a-v) for a, v in zip(z, y)) == eps
                cases += 1
                for extra in (b/(4*q-3), F(1, 10), F(1)):
                    R = r + extra
                    lower, upper, cost = bounds(m, h, t, R)
                    far = max(distance(x, base) for x in (lower, upper))
                    for j in range(m):
                        x = [min(u, lower[j] + row[j]) for u, row in zip(upper, cost)]
                        assert valid(x, h, t, R)
                        assert all(x[i]-x[j] == min(cost[i][j], upper[i]-lower[j])
                                   for i in range(m))
                        far = max(far, distance(x, base))
                        checks += 1
                    if not t:
                        assert far == max(min(1-(4*k+1)*b, (4*k+1)*extra) for k in range(q))
    print(cases, "constrained optima and repairs,", checks, "anchored extremizers")


if __name__ == "__main__":
    heterogeneous()
    ambiguity()
    erase()
    geometry()
