"""Independent move-by-move count, exact flux checks and asymptotic diagnostics."""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import comb


def direct(bound):
    """Track horizontal size, altitude, previous vertical sign at each step number."""
    counts = Counter({(0, 0): 1})
    live = Counter({(0, 0, 0): 1})
    moves = [(1, 2), (1, -2), (2, 1), (2, -1)]
    for i in range(1, bound + 1):
        nxt = Counter()
        for (x, y, old), count in live.items():
            for dx, dy in moves:
                if dy * old > 0 or x + dx > bound:
                    continue
                nxt[x + dx, y + dy, dy] += count
                if y + dy == 0:
                    counts[x + dx, i] += count
        live = nxt
    return counts


def weight(n, i):
    if i == 0:
        return int(n == 0)
    if (n-i) % 2:
        return 0
    a, b, r = (i+1)//2, i//2, i%2
    k = (n-i)//2
    if k < r:
        return 0
    return 2*comb(a, k+r)*comb(b, k-r)


def flux(n, i):
    x, y, z = F(2*i-n, n), F(1, n), n%2
    up = ((1+x+4*y)**2-4*z*z*y*y)*((1-x)**2-16*z*z*y*y)/16
    dn = (x*x-z*z*y*y)*((x-2*y)**2-z*z*y*y)
    return up, dn


def check(bound=96):
    counts = direct(bound)
    for n in range(bound+1):
        w = [weight(n, i) for i in range(n+3)]
        for i in range(n+3):
            assert counts[n, i] == w[i], (n, i)
        assert bool(sum(w)) == (n not in (1, 3))
        if n >= 5:
            values = [flux(n, i) for i in range(n+3)]
            for i in range(n+1):
                assert w[i]*values[i][0] == w[i+2]*values[i+2][1]
    print("Move DP vs. binomial counts, all slices 0 <= n <=", bound, "PASS")
    print("Exact step-two flux at each i for 5 <= n <=", bound, "PASS")
    print("Nonempty cases except n = 1, 3. The empty path has size 0.")
    for n in range(5, 13):
        print(n, sorted((i, counts[n, i]) for i in range(n+1) if counts[n, i]))


def samples():
    with localcontext() as ctx:
        ctx.prec = 45
        q = D(5).sqrt()/5
        alpha = (1+q)/2
        print("Asymptotic diagnostics, decimal columns rounded after exact counting")
        print("   n   E[I]-alpha*n   Var(I)/n         M4             M6")
        for n in (25, 26, 99, 100, 999, 1000, 3999, 4000):
            terms = [(i, weight(n, i)) for i in range(n%2, n+1, 2)]
            total = sum(c for _, c in terms)
            mean = D(sum(i*c for i, c in terms))/total
            var = D(sum(i*i*c for i, c in terms))/total - mean*mean

            def moment(m):
                return sum((i-alpha*n)**m*c for i, c in terms)/total / n**(m//2)

            print(f"{n:4d}  {mean-alpha*n:12.9f}   {var/n:12.9f}  "
                  f"{moment(4):12.9f}  {moment(6):12.9f}")
        print(f"lim   {q-D('0.3'):12.9f}   {q**3:12.9f}  "
              f"{3*q**6:12.9f}  {15*q**9:12.9f}")


if __name__ == "__main__":
    check()
    samples()
