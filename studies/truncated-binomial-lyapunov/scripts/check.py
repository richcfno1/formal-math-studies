from fractions import Fraction as F
from math import comb
from collections import Counter
def weights(n):
    W=[comb(n,j) for j in range(n+1)]
    if n<=14:
        H=Counter(i.bit_count() for i in range(1<<n))
        assert W==[H[j] for j in range(n+1)]
    return W
def row(n):
    W=weights(n)
    for p,y in [(2,n),(4,3*n**2-2*n),(6,15*n**3-30*n**2+16*n)]:
        assert sum(w*(2*j-n)**p for j,w in enumerate(W))==2**n*y
    z=a=b=c=d=0
    for m,w in enumerate(W):
        z+=w
        a+=w*m
        b+=w*m**2
        c+=w*m**3
        d+=w*m**4
        v=F(z*b-a**2,z**2)
        q=F(z**3*d-4*a*c*z**2+6*a*a*b*z-3*a**4,z**4)
        if n<=14:
            assert q==sum(F(W[i],z)*(i-F(a,z))**4 for i in range(m+1))
        if n<=2*m+1:
            if n>=2:assert 1024*v>=n
            assert q<=6*n**2
        if n>2*m:
            B=F(n-m,n-2*m)
            assert z<=B*w
            assert q<=16*(32*B)**4
            if m:assert 4*B*n*v>=m
        yield v,q
data=[list(row(n)) for n in range(193)]
lines=["k N exact variance sum and Lyapunov ratio shown as decimals"]
for k in map(F,["1","1.3","1.99","2","2.01","2.4","3","5","11","24"]):
    s=t=0
    for n in range(1,193):
        v,q=data[n][int(n//k)]
        s+=v
        t+=q
        if n in [48,96,192]:
            lines.append(f"{k} {n} {float(s):.9f} {float(t/s**2):.9f}")
lines.append(f"PASS {sum(map(len,data))} rows, {2**15-1} direct subset checks")

print(lines[-1])
