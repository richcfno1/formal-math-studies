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
def recenter(p,m):
    out=[p[-1]]
    for a in reversed(p[:-1]):
        out=lin(out,-m,1)
        out[0]+=a
    return out
def at(p,a,b):
    v=p[-1]
    q=1
    for y in p[-2::-1]:
        q*=b
        v=v*a+q*y
    return v
def check(N):
    p=L=[1]
    rows=[]
    zcount=0
    for n in range(1,N+1):
        m=n//2
        assert p[0]==factorial((n-1)//2)*4**((n-1)//2)
        assert p[-1]==(n if n%2 else m)
        assert gcd(*p)*rad(n)==n
        f=recenter(p,m)
        if n%2 and m:
            assert 6*f[-2]==n*m*(m+1)
        assert (f[0]==0)==(n%4==0)
        if n%4==0:
            assert f[1]>0
            zcount+=1
        for a in range(-6,7):
            assert (at(f,a,3)==0)==((n==3 and a==-1) or (n%4==0 and a==0))
        if n in [1,2,3,4,7,8,11,12,15,16,27]:
            rows.append(f'n={n:3} center={-m:3} constant={f[0]:15} top={f[-1]:3} scaled value at -1/3={at(f,-1,3)}')
        if n<N:
            if n>=2:p=step(n,p,L)
            if n%2==0:L=lin(L,n//2,1)
    return rows+[f'PASS: {N} rows from original recurrence, integer divisions, endpoint coefficients and gcd, odd second coefficient, {N*13} rational samples, {zcount} centered simple zeros and the exceptional linear root.']
if __name__=='__main__':
    data='\n'.join(check(300))+'\n'

    print(data,end='')
