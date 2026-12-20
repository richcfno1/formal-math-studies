"""Independent first-hit and terminal times by direct iteration of the journal map."""
from array import array
from bisect import bisect_right
from collections import Counter
from math import isqrt


def table(n):
    primes = bytearray([1])*(n+1)
    primes[:2] = b'\x00\x00'
    for i in range(2, isqrt(n)+1):
        if primes[i]:
            primes[i*i::i] = bytes(1 + (n-i*i)//i)
    base = {1: 1}
    height = {1: 0}
    for p in range(2,n+1):
        if primes[p]:
            t, e = p, 1
            while t <= n:
                base[t] = p
                height[t] = e
                t *= p
                e += 1
    return sorted(base), base, height


def trace(n, divisors, base):
    T, x = 1, n
    while x not in base:
        x -= divisors[bisect_right(divisors, x)-1]
        T += 1
    S, W = T, x
    while x > 1:
        x //= base[x]
        T += 1
    return S, T, W


def main():
    size = 10**6
    divisors, base, height = table(size)
    first = array('I',[0])
    F = array('I',[0])
    seen, gaps = Counter(), Counter()
    total = 0
    q = 1
    print('n  F(n)  G_1  G_2  G_3  G_4  sum(T-S)  A(n)')
    for n in range(1, size+1):
        s,t,w = trace(n,divisors,base)
        assert t-s == height[w]
        first.append(w)
        F.append(F[-1] + int(w >= 2))
        if n in base:
            q = n
            assert w == n
        else:
            assert w == first[n-q]
        assert F[n] == F[q-1] + int(q >= 2) + F[n-q]
        assert n==1 or n <= 2*F[n]
        total += t-s
        seen[w] += 1
        gaps[t-s] += 1
        if n in (2,10,100,1000,10000,100000,1000000):
            print(n,F[n],*(seen[j] for j in range(1,5)),total,len(seen))
    assert seen[1] + F[-1] == size
    print('Histogram of T-S:', sorted(gaps.items()))
    print('PASS for all initial states 1..',size)


if __name__ == '__main__':
    main()
