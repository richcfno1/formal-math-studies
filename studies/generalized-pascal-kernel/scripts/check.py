"""Independent test: binomial coefficients, synthetic division and elimination."""
from math import comb

def rows(a,b,n):
    return [[sum(comb(k,j)*b**j*comb(s+k-j,2*k)*a**(s-k-j)
                 for j in range(min(k,s-k)+1)) for k in range(n+2)]
            for s in range(n+2)]

def matrix(a,b,n):
    u,v=rows(a,b,n)[-2:]
    d=[[0]*(n+2) for _ in range(n+2)]
    for i in range(n,-1,-1):
        for j in range(n+1):
            d[i][j]=v[i+1]*u[j]-u[i+1]*v[j]+(d[i+1][j-1] if j else 0)
    for i in range(n+2):
        for j in range(n+2):
            assert d[i-1][j]-d[i][j-1] == v[i]*u[j]-u[i]*v[j]
    return [r[:-1] for r in d[:-1]]

def determinant(m):
    m=[row[:] for row in m]
    sign=prev=1
    for k in range(len(m)-1):
        if not m[k][k]:
            j=next((i for i in range(k+1,len(m)) if m[i][k]),None)
            if j is None: return 0
            m[j],m[k]=m[k],m[j]
            sign=-sign
        for i in range(k+1,len(m)):
            for j in range(k+1,len(m)):
                z=m[i][j]*m[k][k]-m[i][k]*m[k][j]
                assert z%prev==0
                m[i][j]=z//prev
        prev=m[k][k]
    return sign*m[-1][-1]

def rank(m,p):
    m=[row[:] for row in m]
    r=0
    for j in range(len(m)):
        k=next((i for i in range(r,len(m)) if m[i][j]%p),None)
        if k is None: continue
        m[r],m[k]=m[k],m[r]
        for i in range(r+1,len(m)):
            m[i]=[(u*m[r][j]-v*m[i][j])%p for u,v in zip(m[i],m[r])]
        r+=1
    return r

dc=rc=0
primes=[2,3,5,7,11,13]
for a in range(-6,7):
    for b in range(-6,7):
        for n in range(13):
            d=matrix(a,b,n)
            assert determinant(d)==a**comb(n+1,2)*(a+b)**n*(a+2*b)**comb(n,2)
            dc+=1
            for p in primes:
                expected=1 if (a+b)%p==0 else 1+n//2 if a%p==0 else 1+(n+1)//2 if (a+2*b)%p==0 else n+1
                assert rank(d,p)==expected
                rc+=1
msg=f"PASS: {dc} integer determinants, {rc} ranks mod primes {primes}.\n-6 <= a,b <= 6; 0 <= n <= 12.\n"
print(msg)
