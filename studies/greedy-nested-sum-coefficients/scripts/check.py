"""Independent exact checks. Run with stock Python 3.10 or later."""
from collections import defaultdict
from math import comb, factorial


def coeff(a):
    h, c = 0, 1
    for x in a:
        h += x - 1
        if h < 0:
            return 0
        c *= comb(h + 1, x)
    return c if h == 0 else 0


def candidates(a):
    b = list(a) + [0]
    for i in reversed(range(len(b))):
        if (i == 0 or b[i] != b[i-1]) and (i == len(a) or b[i] == b[i+1]):
            c = b.copy()
            c[i] += 1
            yield i + 1, tuple(c), coeff(c)


def expansion(limit=10):
    f = {(): 1}
    for n in range(1, limit + 1):
        g = defaultdict(int)
        for a, v in f.items():
            for i in range(n):
                b = [*a, 0]
                b[i] += 1
                g[tuple(b)] += v
        assert all(coeff(a) == v for a, v in g.items())
        assert sum(g.values()) == factorial(n)
        f = g
    print("Literal expansion: checked every coefficient through", limit)


def dynamic(limit):
    # State h is the current prefix sum minus the number of processed variables.
    # The transition h -> q appends exponent q+1-h, with weight binom(q+1,h).
    dp = [(1,1)]
    for n in range(1, limit+1):
        new = []
        for q in range(limit+1-n):
            vals = [(dp[h][0]*comb(q+1,h), dp[h][1])
                    for h in range(min(len(dp), q+2))]
            top = max(v for v,_ in vals)
            new.append((top, sum(c for v,c in vals if v == top)))
        yield new[0]
        dp = new


def main():
    expansion()
    ways = []
    a = ()
    for n, (m, count) in enumerate(dynamic(150), start=1):
        c = list(candidates(a))
        a, s = max(((b, v) for _,b,v in c), key=lambda z: z[1])
        assert s == m
        if count > 1:
            ways.append((n,count))
        if n == 16:
            print("p. 11 candidate scores (1-based)", [(i,v) for i,_,v in c])
            assert s == 385351680
        if n == 34:
            assert count >= 2
            print("m_34",m)
            print("maximal candidates from selected row 33", [b for _,b,v in c if v == m])
    print("Greedy agrees with dynamic program through n=150.")
    print("Nonunique levels (n, number of maximizers)")
    print(ways)


if __name__ == "__main__":
    main()
