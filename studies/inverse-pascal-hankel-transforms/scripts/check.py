"""Direct integer matrix operations, independent of the power series construction."""
from math import comb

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


N=14
ids=range(2*N+1)
def lower(f):
    return [[f(i,j) if i>=j else 0 for j in ids] for i in ids]

def mul(L,R):
    return lower(lambda i,j:sum(L[i][k]*R[k][j] for k in range(j,i+1)))

def inverse(L):
    assert all(L[i][i]==1 for i in ids)
    A=lower(lambda i,j:int(i==j))
    for i in ids:
        for j in range(i):
            A[i][j]=-sum(L[i][k]*A[k][j] for k in range(j,i))
    return A

def T(r):
    return lower(lambda i,j:sum(comb(j,k)*r**k*comb(i-k,j) for k in range(j+1)))

def A(p):
    def term(i,j):
        s=0
        for k in range(j+1):
            q=i-j-k
            if q>=0:
                s+=comb(j,k)*p**k*comb(j+q//2,j)*p**(q//2)
        return s
    return lower(term)

def diagonal(S):
    return [sum(S[n-k][k] for k in range(n//2+1)) for n in ids]

def hankel(s,n):
    return determinant([[s[i+j] for j in range(n+1)] for i in range(n+1)])

def coefficients(r):
    v=[1,1,-r-2,-r]+[0]*(N-3)
    for i in range(2,N+1):
        v[i]+=2*(r+2)*v[i-2]
        if i>=4: v[i]-=r*r*v[i-4]
    return v

B=T(0)
Bi=inverse(B)
count=0
for r in range(-6,7):
    S=inverse(T(r))
    C=mul(Bi,mul(S,B))
    assert C==inverse(A(r+1))
    s,c,d=map(diagonal,[S,C,inverse(A(r))])
    e=coefficients(r)
    f=coefficients(r-1)
    for n in range(N+1):
        j=comb(n,2)
        a=2*((n-1)**2//4)
        assert hankel(s,n)==r**j*(r+1)**((n*n+1)//2)*e[n]
        assert hankel(c,n)==r**j*(r+1)**a*e[n]
        assert hankel(d,n)==(r-1)**j*r**a*f[n]
        if n==2: assert hankel(c,n)-hankel(d,n)==2*r+1
        count+=3
msg=f"PASS. {count} integer determinant comparisons, -6 <= r <= 6, 0 <= n <= 14.\n13 conjugacy identities on 29 x 29 matrix sections.\n"
print(msg)
