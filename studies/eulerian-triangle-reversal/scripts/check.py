"""Exact verification independent of Lean. Direct series arithmetic and interpolation."""
from fractions import Fraction as Q
from math import comb,factorial

N=12
R=range(N+1)
def convolve(a,b):
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in R]
def exponential(u):
    return [u**i/Q(factorial(i)) for i in R]
def power(d,x):
    # Ordinary generalized binomial expansion of (1+d)^x with d(0)=0.
    assert not d[0]
    a=[Q(1)]+[Q(0)]*N
    g=a.copy()
    c=Q(1)
    for k in range(1,N+1):
        a=convolve(a,d)
        c*=Q(x-k+1,k)
        g=[v+c*w for v,w in zip(g,a)]
    return g
def rows(t,r,output):
    a,b=(1,t) if output else (t,1)
    c=(1-r*t) if output else r*(t-1)
    tail=[Q(0)]+[-b*(a-b)**(j-1)/Q(factorial(j)) for j in range(1,N+1)]
    return [v*factorial(i) for i,v in enumerate(convolve(exponential(c),power(tail,-r-1)))]

def interpolate(samples):
    co=[Q(0)]*len(samples)
    for i,x in enumerate(samples):
        f=[Q(1)]
        for j in range(len(samples)):
            if i==j:continue
            f=[(a-j*b)/(i-j) for a,b in zip([Q(0)]+f,f+[Q(0)])]
        co=[a+x*b for a,b in zip(co,f)]
    return co
def interpolate_rows(r,output):
    raw=[rows(t,r,output) for t in R]
    return [interpolate([raw[t][i] for t in range(i+1)]) for i in R]

log=[]
def note(*a):
    log.append(" ".join(map(str,a)))
for r in map(Q,[-3,-2,Q(-11,10),-1,Q(-1,3),0,Q(1,2),1,2,3,5]):
    f=interpolate_rows(r,False)
    g=interpolate_rows(r,True)
    for n in R:
        tr=[sum(comb(n,k)*(1-r)**(n-k)*f[k][k-i] for k in range(i,n+1)) for i in range(n+1)]
        assert tr==g[n] and tr==tr[::-1] and tr[0]==1
        if n: assert tr[1]==n+(r+1)*(2**n-1-n)
        if r>=-1:
            assert all(x>=comb(n,j) for j,x in enumerate(tr))
            assert all(tr[j]<tr[j+1] for j in range(n//2))
        rem=tr.copy()
        for j in range(n//2+1):
            a=rem[j]
            if r>=-1:assert a>=0
            if r.denominator==1 and r>=-1:assert a.denominator==1
            for k in range(j,n-j+1):rem[k]-=a*comb(n-2*j,k-j)
        assert not any(rem)
    for t in [Q(-3,5),Q(7,2),Q(13)]:
        for h,o in [(f,False),(g,True)]:
            assert [sum(c*t**i for i,c in enumerate(row)) for row in h]==rows(t,r,o)
    note("r =",r,"row 4",*[str(v) for v in g[4]],"row 12, index 1",g[12][1])
note("PASS",11*13,"rows",11*13*14//2,"transformed entries")
print(*log,sep="\n")
