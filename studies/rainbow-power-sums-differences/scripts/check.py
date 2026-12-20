"""Independent enumeration using the original equation, indexed paths, and label counts."""
from functools import lru_cache
from itertools import product
from math import comb, factorial

@lru_cache(None)
def totals(m, r):
    if r == 0:
        return 0, 0
    if m == 0:
        return int(r == 1), 0
    a,b = totals(m-1, r)
    return a+b, (r-1)*a + b + r*totals(m-1,r-1)[0]

def cut_count(m,r):
    # Choose start and stop cuts of the non-root intervals.
    return r*sum(comb(m+1,2*j) * sum((-1)**i*comb(r-1,i)*(r-1-i)**j
                for i in range(r)) for j in range((m+1)//2+1))

def triples(n,k,sign):
    return {tuple(sorted((x, y, z)))
            for z in range(n) for y in range(n)
            for x in [(pow(z,k,n)-sign*y)%n] if len({x,y,z}) == 3}

def free(c, edges):
    return not any(len({c[i],c[j],c[k]})==3 for i,j,k in edges)

def words(n,r):
    m = (n-1)//2
    S = set()
    for w in product(range(r),repeat=m+1):
        if len(set(w)) < r:
            continue
        if any(w[i] != w[i+1] and w[0] not in w[i:i+2] for i in range(m)):
            continue
        S.add(tuple(w[min((-x)%n,(x-1)%n)] for x in range(n)))
    return S

def brute(n,k,sign,r):
    edges = triples(n,k,sign)
    return {c for c in product(range(r),repeat=n)
            if len(set(c)) == r and free(c,edges)}

for n in range(3,151):
    for r in range(1,(n+1)//4+3):
        m = (n-1)//2
        count = sum(totals(m,r))
        assert count == cut_count(m,r)
        assert (count > 0) == (r <= 1+(n+1)//4)
print('Word counts match the cut formula and positivity threshold for 3 <= n <= 150.')

for p in (3,5,7):
    for k in (p-1,2*(p-1)):
        assert not brute(p,k,-1,3)
        for r in (3,4):
            actual = brute(p,k,+1,r)
            assert actual == words(p,r)
            print('p =',p,' k =',k,' r =',r,' exact rainbow-free sum colourings =',len(actual))
            if p==7 and k==6 and r==3:
                chosen = (0,0,1,0,2,0,1)
                assert chosen in actual
                print('Witness:',chosen)
for p in (7,11,13,17,19,23,29,31,37):
    r = 1+(p+1)//4
    m = (p-1)//2
    c = [(i+1)//2 if i%2 else 0 for x in range(p) for i in [min((-x)%p,(x-1)%p)]]
    assert len(set(c))==r and free(c,triples(p,p-1,+1))
    assert sum(totals(m,r)) == factorial(r) * (1 if m%2 else m+1)
    print('p =',p,' plus threshold =',r+1,' extremal count =',sum(totals(m,r)))
print('Finite checks passed.')
