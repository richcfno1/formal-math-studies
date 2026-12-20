"""Independent exact finite comparisons. Python standard library only."""
from math import gcd
from itertools import combinations


def parts(n, limit):
    if not n:
        yield ()
    for f in range(1, min(n, limit)+1):
        for tail in parts(n-f, f):
            yield (f,)+tail


def triples(p, strong=False):
    # Beyond the first zero the interpolated value increases with k.
    p = p+(0,)
    for i, j, k in combinations(range(len(p)), 3):
        h = p[j]*(k-i)-p[i]*(k-j)-p[k]*(j-i)
        if h > (0 if strong else k-i-1):
            return False
    return True


def ordered(width=0, ea=0, eb=1, e=0, p=()):
    n = sum(p)
    assert n <= e <= 2*n and len(p) == width
    assert p not in chain[n]
    chain[n].add(p)
    for a in range(1, M-n-width+1):
        for b in range(1, min(M-n, (M-n)//(width+1))+1):
            if b*ea >= eb*a:
                break
            v = tuple((b*(a-j)+a-1)//a for j in range(a))
            if n+width*b+sum(v) > M:
                break
            ordered(width+a, a, b, e+(width+a)*b, tuple(x+b for x in p)+v)


M = 32
chain = [set() for _ in range(M+1)]
ordered()
printed = [1,1,2,3,4,7,9,11,17,23,28,39,48,59,79,100,121,152,185,225,280]
tri = [1]+[0]*M
for i in range(1, M+1):
    t = i*(i+1)//2
    for j in range(t,M+1):
        tri[j] += tri[j-t]
print("n   p(n)   pc(n)   psc(n)")
for n in range(M+1):
    P = list(parts(n, n))
    C = {p for p in P if triples(p)}
    S = {p for p in P if triples(p, True)}
    assert chain[n]==C and S <= C and len(S) == tri[n]
    if n < len(printed):
        assert len(C)==printed[n]
    print(f"{n:2d}  {len(P):5d}   {len(C):5d}    {len(S):5d}")

print("level   band sizes   pool size   lower estimate")
for s in range(5):
    cards = []
    for i in range(s+1):
        x,y = 16**i,16**(s-i)
        cards.append(sum(gcd(a,b)==1 for a in range(x//16+1,x+1) for b in range(1,y+1)))
        assert x*y <= 8*cards[-1] and cards[-1] <= x*y
    print(s, cards, sum(cards), (s+1)*(16**s)/8)
