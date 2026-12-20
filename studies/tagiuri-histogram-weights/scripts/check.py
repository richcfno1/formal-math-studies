"""Independent finite checks. Standard Python, no Lean artifacts required."""
from math import isqrt, prod
from itertools import product
from collections import Counter

def matchings(xs):
    if not xs:
        yield ()
    else:
        for i in range(1,len(xs)):
            for p in matchings(xs[1:i]+xs[i+1:]):
                yield ((xs[0],xs[i]),)+p

def design(q):
    if q==1: return [(1,-1)]
    if q==2: return [(1,-2),(2,-1)]
    r=(isqrt(8*q+1)-1)//2
    perm=[2,5,4,1,6,3] if r%2 else []
    for k in range(4 if r%2 else 1,r,2):
        a=len(perm)
        perm += list(range(a+k+2,a+2*k+2))+list(range(a+1,a+k+2))
    perm += list(range(len(perm)+1,q+1))
    assert sorted(perm)==list(range(1,q+1))
    return [(i,-j) for i,j in enumerate(perm,1)]

def closed(p):
    h=Counter(x+y for x,y in p)
    h[0]+=len(p)
    return {x:v*2**(len(p)-1) for x,v in h.items()}

def fib(n):
    a,b=0,1
    for _ in range(abs(n)): a,b=b,a+b
    return -a if n<0 and not n%2 else a

def direct(p):
    h=Counter()
    vals={n:0 for n in (-10,0,3,12)}
    for take in product((True,False),repeat=len(p)):
        for use,(x,y) in zip(take,p):
            if use:
                h[0]+=1
                h[x+y]+=1
        for n in vals:
            vals[n]+=prod(fib(n)*fib(n+x+y) if use else
              (-1)**abs(n)*fib(x)*fib(y) for use,(x,y) in zip(take,p))
    for n,value in vals.items():
        assert value==prod(fib(n+x)*fib(n+y) for x,y in p)
    return h

def maximum(q):
    return 1 if q==1 else (isqrt(8*q+1)+1)//2

def check():
    rows=['q   matchings  maximum  optimal matchings']
    total=0
    for q in range(1,8):
        dist=Counter()
        for p in matchings(list(range(-q,0))+list(range(1,q+1))):
            h=closed(p)
            if q<=5: assert h==direct(p)
            dist[len(set(h.values()))]+=1
        assert max(dist)==maximum(q)
        rows.append(f"{q} {sum(dist.values()):11} {max(dist):8} {dist[max(dist)]:18}")
        total+=sum(dist.values())
    for q in range(1,1001):
        assert len(set(closed(design(q)).values()))==maximum(q)
    for b in range(25):
        q=4*b+2
        S=q*(q+1)//2
        assert S%2==1
        h=Counter()
        for i in range(1,q+1):
            for j in range(1,i+1):
                rest=[x for x in range(-q,q+1) if x not in (0,-i,j)]
                h.update(rest+[0,j-i]+rest)
        assert all(h[x]==2*(S-(q+1-x)) for x in range(1,q+1))
        assert len(set(h.values()))>=q
    rows+=[f"All {total} perfect matchings through q=7.",
           "Direct expansion and integer evaluation through q=5.",
           "Extremizers q=1..1000. Single replacements q=4b+2, b=0..24.",
           "PASS"]
    return '\n'.join(rows)+'\n'

if __name__=="__main__":
    assert __debug__
    log=check()

    print(log,end="")
