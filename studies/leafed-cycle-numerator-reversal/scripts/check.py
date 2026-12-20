"""Independent integer computations for leafed cycles. Uses Python stdlib only."""
from itertools import product
from math import comb

def convolution(a, b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if not x: continue
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def defect(f):
    a=f+[0]
    return [x-y for x,y in zip(a,a[::-1])]

def counts(n, limit, bounded=False):
    table=[[0]*n for _ in range(limit+1)]
    table[0][0]=1
    for i in range(n):
        for m in range(1,limit+1):
            for r in range(n): table[m][r]+=table[m-1][(r-i)%n]
        if bounded:
            for m in range(limit,n-1,-1):
                for r in range(n): table[m][r]-=table[m-n][r]
    return [row[0] for row in table]

def binomial(n,h):
    p=[0]*(n*h+1)
    for i in range(h+1): p[n*i]=(-1)**i*comb(h,i)
    return p

for k in range(1,7):
    n=2**k
    h=n*k//2
    t=[1]
    for i in range(k):
        t=convolution(t,binomial(n//2**(i+1),2**i))
    d=convolution(t,binomial(n,1))
    g=counts(n,h+n+3)
    f=convolution(d,g)[:len(g)]
    assert f[h-1]==1 and not any(f[h:])
    f=f[:h]
    assert defect(f)==t
    assert t[1]==-n//2
    print(f"n={n}, degree={h-1}, linear defect={t[1]}, checked through m={len(g)-1}")
    if n<=8: print("  f =",f,"\n  T =",t)
    if n<=16:
        v=counts(n,n*(n-1),bounded=True)
        assert v[-1]==0 and v[-2]==1
        assert defect(v[:-1])==binomial(n,n-1)
        print("  Residue box checked, total =",sum(v))

# Direct enumeration of 4-cycle points. The matrix inverse entries
# 1+min(i,j)-ij/4 lie in [1,2], hence x_i <= 2*x_0.
for m,g in enumerate(counts(4,6)):
    valid=[]
    for y in product(range(2*m+1),repeat=3):
        x=(m,)+y
        c=[(2+(i==0))*x[i]-x[i-1]-x[(i+1)%4] for i in range(4)]
        if min(c)<0:continue
        t=sum(j*u for j,u in enumerate(c))
        assert sum(c)==m and t%4==0
        assert all(x[i]==m-i*t//4+sum(min(i,j)*c[j] for j in range(4)) for i in range(4))
        valid.append(x)
    assert len(valid)==g
    print("Direct count n=4, m=",m," -> ",g)
