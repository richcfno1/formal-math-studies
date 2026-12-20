"""Independent exhaustive check for five triples, then interval tests in the infinite family."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb, isqrt, prod

SCALE = 10**12


def require(ok):
    if not ok:
        raise AssertionError("independent check failed")


@cache
def phi(p):
    # sqrt(p)+1/sqrt(p) = sqrt((p+1)^2/p), with a certified interval.
    a = isqrt(((p+1)*SCALE)**2 // p)
    require(a*a*p <= ((p+1)*SCALE)**2 < (a+1)**2*p)
    return a, a+1


def bounds(products):
    values = tuple(phi(p) for p in products)
    return sum(v[0] for v in values), sum(v[1] for v in values)


def extend(types, i):
    # An incidence mask records which of i labeled edges contain a vertex.
    # Sorting quotients only by vertex names. New vertices share mask 2^i.
    bit = 1 << i
    for m in range(min(3,len(types))+1):
        for old in combinations(range(len(types)),m):
            if m == 3 and types[old[0]] & types[old[1]] & types[old[2]]:
                continue
            updated = list(types)
            for j in old:
                updated[j] |= bit
            yield tuple(sorted(updated + [bit]*(3-m)))


def data(row):
    edges = [tuple(i for i,x in enumerate(row) if x & (1<<j)) for j in range(5)]
    require(len(set(edges)) == 5 and all(len(edge)==3 for edge in edges))
    d = tuple(x.bit_count() for x in row)
    vals = tuple(sorted(prod(d[i] for i in e) for e in edges))
    return tuple(sorted(d)),vals


def count_rows(i):
    """Allow duplicate edges, then invert the partition of their labels into equal edges."""
    counts = {}
    for m in range(1,i+1):
        # [x_1^3 ... x_m^3] product_{nonempty S} (1-prod_{j in S}x_j)^(-1).
        coefficients = {(0,)*m:1}
        for mask in range(1,1<<m):
            nxt = coefficients.copy()
            for key,a in coefficients.items():
                for copies in (1,2,3):
                    exps = tuple(x + (copies if mask & (1<<j) else 0)
                                 for j,x in enumerate(key))
                    if max(exps)>3:
                        break
                    nxt[exps] = nxt.get(exps,0)+a
            coefficients = nxt
        counts[m] = coefficients[(3,)*m] - sum(stirling(m,t)*counts[t] for t in range(1,m))
    return counts


@cache
def stirling(m,t):
    if m==0 or t==0:
        return int(m==t)
    return stirling(m-1,t-1)+t*stirling(m-1,t)


def small():
    expected = count_rows(5)
    all_rows = {()}
    for i in range(5):
        all_rows = {t for row in all_rows for t in extend(row,i)}
        require(len(all_rows)==expected[i+1])
        print(i+1,"labeled triples, unordered vertex masks",len(all_rows))
    cases = [data(row) for row in all_rows]
    scores = {s:bounds(s) for d,s in cases}
    best = max(scores,key=lambda s:scores[s][0])
    require(max(b for s,(a,b) in scores.items() if s!=best) < scores[best][0])
    win = [d for d,s in cases if s==best]
    print("maximizers",len(win),sorted(set(win)),best, "interval /",SCALE,scores[best])
    require(len(win)==30)
    require(set(win)=={(1,3,3,4,4)})
    require(best==(16,36,36,48,48))
    balanced = [s for d,s in cases if d==(3,)*5]
    require(len(balanced)==12 and all(s==(27,)*5 for s in balanced))
    require(bounds((27,)*5)[1] < scores[best][0])
    print("balanced cases on five vertices",len(balanced),"interval /",SCALE,bounds((27,)*5))


def sample(k,n,r):
    c,d = comb(n,k),comb(n-1,k-1)
    m = c+r
    require(3<=k and 1<=r and 2*r*k<=n and c<m<comb(n+1,k))
    edges = list(combinations(range(n),k))
    edges += [t+(n,) for t in list(combinations(range(n),k-1))[:r]]
    require(len(set(edges))==m)
    degrees = [sum(v in e for e in edges) for v in range(n+1)]
    require(sum(degrees)==m*k)
    low,high = bounds(prod(degrees[v] for v in e) for e in edges)
    ceiling = m*phi((d-1)**k)[1]
    require(low>ceiling)
    require(Q(d-k*r,n)>Q(n-4,2))
    print("k,n,r,m",k,n,r,m,"degrees",degrees,
          "lower certified gap",Q(low-ceiling,SCALE))


if __name__=="__main__":
    small()
    for params in ((3,6,1),(3,12,2),(3,18,3),(4,8,1),(4,16,2),(5,10,1),(6,12,1)):
        sample(*params)
