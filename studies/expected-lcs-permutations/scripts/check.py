"""Independent finite checks, including a direct LCS scan of the full-size example."""
from fractions import Fraction
from itertools import product
from bisect import bisect_left

log=[]
def record(*args):
    s=' '.join(map(str,args))
    print(s,flush=True)
    log.append(s)

def values(p,mask):
    return sorted(range(p),key=lambda x:x^mask)

def chain(p,z,w):
    # Invert the order for z, compute the key for w and run patience sorting.
    t,u,v=z
    s,a,b=w
    base=1<<p.bit_length()
    order=values(p,v)
    piles=[]
    seen=0
    for x in values(p,u):
        for d in range(p):
            for lead in order:
                m=(d-2*lead*t)%p
                c=(x-t*(lead*t+m))%p
                y=(s*(lead*s+m)+c)%p
                e=(2*lead*s+m)%p
                key=((y^a)*base+e)*base+(lead^b)
                j=bisect_left(piles,key)
                if j==len(piles):piles.append(key)
                else:piles[j]=key
                seen+=1
    assert seen==p**3
    return len(piles)

def cap(p,u,a):
    return 1<<(p.bit_length()-(u^a).bit_count())

def check(p,z,w):
    t,u,v=z
    s,a,b=w
    L=chain(p,z,w)
    bound=4*(1<<p.bit_length()) if t!=s else p*cap(p,u,a)*cap(p,v,b)
    assert 1<=L<=bound
    if z==w:assert L==p**3
    return L,bound

for p in (3,7,127):
    k=p.bit_length()
    M=1<<k
    for u in range(M):
        assert sum(cap(p,u,a) for a in range(M))==3**k
    if p<127:
        seeds=list(product(range(p),range(M),range(M)))
        rows=seeds if p==3 else seeds[::71]
        biggest=max(sum(check(p,z,w)[0] for w in seeds) for z in rows)
        mean=Fraction(biggest,len(seeds))
        assert mean<=4*M+Fraction(3,2)**(2*k)
        record('p',p,'tested row count',len(rows),'of',len(seeds),'largest tested row mean',mean)
    else:
        n=p**3
        assert n==2048383 and 804**2<n
        mean=4*M+Fraction(3,2)**(2*k)
        assert mean<804
        record('p',p,'exact row bound',mean,'< 804, alphabet',n,'seeds',p*M*M)
        z=(13,22,65)
        for w in [(47,116,1),(13,116,1),(13,105,62)]:
            L,b=check(p,z,w)
            record('Full scan',z,w,'LCS',L,'bound',b)
record('PASS. All finite checks succeeded. These tests are separate from the Lean proof.')
