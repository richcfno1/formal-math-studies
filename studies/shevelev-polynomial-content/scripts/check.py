"""Independent integer long division directly from (1) and (2)."""
from math import gcd, factorial
def lin(p,a,b):
    return [a*p[0]]+[a*x+b*y for x,y in zip(p[1:],p)]+[b*p[-1]]
def total(*polys):
    return [sum(p[i] for p in polys if i<len(p)) for i in range(max(map(len,polys)))]
def shift(p):
    q=[p[-1]]
    for c in p[-2::-1]:
        q=lin(q,1,1)
        q[0]+=c
    return q
def over(a,b):
    q,r=divmod(a,b)
    assert not r
    return q
def step(n,p,L):
    if n%2==0:
        u=total(lin(p,4*n,4),lin(shift(p),2*n+2,4),lin(L,n,4))
        return [over(x,4) for x in u]
    u=total(lin(p,2*n,2),lin(shift(p),n,2),lin(L,n,4))
    out=[]
    for i in range(len(u)-1):
        out.append(over(u[i],4*n))
        u[i+1]-=8*out[-1]
    assert u[-1]==0
    return out
def rad(n):
    r=1
    for d in range(2,n+1):
        if n%d==0:
            r*=d
            while n%d==0:n//=d
    return r
def check(N):
    p=L=[1]
    rows=[]
    for n in range(1,N+1):
        m=(n-1)//2
        assert p[0]==factorial(m)*4**m
        assert len(p)==m+1 and p[-1]==(n if n%2 else n//2)
        g=gcd(*p)
        assert g*rad(n)==n
        if n in [1,2,4,9,12,18,27,72,81,125,128,225,243,N]:
            rows.append(f'n={n:3} degree={m:3} leading={p[-1]:3} content={g:3} radical={rad(n):3}')
        if n<N:
            if n>=2:p=step(n,p,L)
            if n%2==0:L=lin(L,n//2,1)
    return rows+[f'PASS: all {N} rows, integer divisions in the defining recursions, degree, endpoints and coefficient gcd.']
if __name__=='__main__':
    data='\n'.join(check(300))+'\n'
    print(data,end='')
