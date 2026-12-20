"""Regular square-root continued fractions, computed by integer complete quotients."""
from itertools import product
from math import isqrt


def period(D):
    a = isqrt(D)
    assert D > a*a
    m, q, t, block = 0, 1, a, []
    while t != 2*a:
        m = q*t - m
        assert (D-m*m) % q == 0
        q = (D-m*m)//q
        t = (a+m)//q
        block.append(t)
    return a, tuple(block)


def matrix(word):
    p, q, r, s = 1, 0, 0, 1
    for u in word:
        p, q, r, s = p*u+q, p, r*u+s, r
    return p, q, r, s


def balanced(v):
    p, q, r, s = matrix(v)
    return p == q + r + s


def instances(v, k):
    w = v*k + (1,)
    p, q, r, s = matrix(w)
    e = p*s-q*r
    assert e*e == 1 and balanced(v) and p+r == 2*q
    c = e*q*(s-q)
    h = 2*e*s*(s-q)+1
    n0 = (max(v)+1-c+p-1)//p
    for n in range(n0, n0+3):
        a, d = p*n+c, 2*r*n+h
        D = a*a+d
        assert 0 < d < 2*a
        assert period(D) == (a, w + (a-1,) + w[::-1] + (2*a,))
        yield D


def main():
    print("sqrt(1487)", period(1487))
    print("v=(1,1,3), three D with a > max(v) at each k")
    for k in range(1,6):
        print(k, list(instances((1,1,3), k)))
    count = 0
    for length in range(1,6):
        words = [v for v in product(range(1,7),repeat=length) if balanced(v)]
        print("length", length, "balanced in [1,6]",len(words),"examples",words[:5])
        for v in words:
            for k in range(1,6):
                count += len(list(instances(v, k)))
    print("Verified periods from formulas",count)
    found = 0
    for D in range(2,20001):
        if isqrt(D)**2 == D:
            continue
        a, w = period(D)
        if len(w) % 2 or len(w) < 6:
            continue
        j = len(w)//2 - 1
        if w[j] == a-1 and w[j-1] == 1:
            v = w[:j-1]
            p, q, r, s = matrix(v+(1,))
            assert balanced(v)
            c = (p*s-q*r)*q*(s-q)
            assert (a-c) % p == 0
            assert (D-a*a)*p == 2*a*r+2*s-r
            found += 1
    print("Matching periods through 20000, inverse test passed",found)


if __name__ == '__main__':
    main()
