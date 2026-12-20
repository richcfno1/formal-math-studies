"""Independent expansion using exp(H-1) = sum_j (H-1)^j / j!, truncated exactly."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, prod, lcm


def rising(k, n):
    return prod(range(k, k+n))


def den(K, n):
    return factorial(n)*prod(rising(k, n) for k in K)


def box(w, n):
    return prod(rising(k, n) for k in range(1, w+1))


def series(K, N):
    h = [Fraction(1, den(K, i)) for i in range(N+1)]
    b = [Fraction(1)]+[Fraction(0)]*N
    f = b.copy()
    for j in range(1, N+1):
        f = [Fraction(0)]*j + [sum(f[n-i]*h[i] for i in range(1, n-j+2))/j
                                for n in range(j, N+1)]
        b = [x+y for x, y in zip(b, f)]
    return tuple(den(K, i)*b[i] for i in range(N+1))


def shape(K):
    return all(K.count(k-1) >= K.count(k) for k in K if k>1)


def valuation(m, p):
    i = 0
    while m and m%p == 0:
        m //= p
        i += 1
    return i


def main():
    n = 9
    seqs, scaled, preserved = set(), set(), set()
    for r in range(6):
        for K in combinations_with_replacement(range(1, 7), r):
            w = sum(k-1 for k in K)
            f = series(K, n)
            assert f[0] == f[1] == 1 and min(f)>0
            if K in [(2,), (1, 2), (2, 3), (1, 2, 3), (2, 2)]:
                print("K =", K, ":", *f)
            good = all(x.denominator==1 for x in f)
            if K == (1, 2):
                assert f[:8] == (1,1,4,37,641,18276,789377,48681011)
            if r <= 2 or len(set(K)) == 1:
                assert good == shape(K)
            if shape(K):
                assert good
            for i, x in enumerate(f):
                assert prod(box(k-1, i) for k in K)%x.denominator == 0
                assert box(w, i)%x.denominator == 0
            g = tuple(box(w+1, i)*x for i, x in enumerate(f))
            assert all(x.denominator==1 for x in g)
            seqs.add(f)
            scaled.add(g)
            preserved.add(f if shape(K) else g)
    assert len(seqs) == len(scaled) == len(preserved) == 462
    print("Different prefixes through n=9 for each of three rules:", len(seqs))
    for family in (seqs, scaled, preserved):
        assert len(set(map(frozenset,family))) == 462
        assert all(all(x < y for x,y in zip(s[1:],s[2:])) for s in family)
    print("Different unordered value sets through n=9 for each of three rules:", len(seqs))
    for w in range(16):
        primes = [p for p in range(2,w+2) if all(p%q for q in range(2,p))]
        todd = prod(p**(w//(p-1)) for p in primes)
        # K of bounded weight, omitting ones (which can only cancel denominators).
        def denominators(v, lo, frac):
            yield frac.denominator
            for a in range(lo, v+1):
                yield from denominators(v-a, a, frac*Fraction(a+2, a+1))
        assert lcm(*denominators(w, 1, Fraction(1))) == todd
        print("second coefficient, weight <=", w, "lcm =", todd)
    hits = 0
    for a in range(1, 6):
        for r in range(2, 5):
            f = series((a+1,)*r, 36)
            for p in (3,5,7,11,13,17,19):
                if p>2*a:
                    m = 2*(p-a)
                    assert all(x.denominator%p for x in f[:m])
                    assert valuation(f[m].denominator, p) == r-1
                    hits += 1
    print("First obstruction tests:", hits)


if __name__ == "__main__":
    main()
