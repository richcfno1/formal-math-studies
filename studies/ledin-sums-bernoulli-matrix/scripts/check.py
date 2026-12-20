"""Recover all sequences from equations at n=0,1,2, then test the full rows."""
from fractions import Fraction as R
from math import comb
M=40
F=[0,1]
for _ in range(50): F.append(sum(F[-2:]))
def s(m,n):return sum(k**m*F[k] for k in range(1,n+1))
def p(m,n):return sum(k**m for k in range(1,n+1))
def L(A,m,n):return sum((-1)**j*comb(m,j)*A[j]*n**(m-j) for j in range(len(A)) if j<=m)
U,V,K=[],[],[]
for m in range(M+1):
    c,d,e=[s(m,n)-L(U,m,n)*F[n]-L(V,m,n)*F[n+1] for n in range(3)]
    U.append((-1)**m*(d-c))
    V.append((-1)**m*(e-d))
    K.append(c-(e-d))
    for n in range(51):
        assert s(m,n)==L(U,m,n)*F[n]+L(V,m,n)*F[n+1]+K[m]
# Recover Faulhaber polynomials by discrete integration, then shift.
B=[[R(1)]]
for m in range(M):
    a=[R(0)]*(m+2)
    for j in reversed(range(m+1)):
        a[j+1]=(R(j==m)-sum((-1)**(i-j+1)*comb(i,j)*a[i] for i in range(j+2,m+2)))/(j+1)
    b=[sum(a[i]*comb(i,j) for i in range(j,m+2))+(j==m) for j in range(m+2)]
    B.append(b)
    def row(g):return sum(b[j]*g(j) for j in range(m+1))
    assert K[m+1]==-(m+1)*row(K.__getitem__)
    for n in range(51):
        assert L(U,m+1,n)==(m+1)*(p(m,n+1)-row(lambda j:L(U,j,n)))
        assert L(V,m+1,n)==(m+1)*(p(m,n)-row(lambda j:L(V,j,n)))
    assert U[m+1]==(-1)**m*(m+1)*(row(lambda j:(-1)**j*U[j])-1)
    assert V[m+1]==(-1)**m*(m+1)*row(lambda j:(-1)**j*V[j])
G=[[-K[m]]+[-comb(m,j)*(-1)**(m-j)*U[m-j] for j in range(m)] for m in range(M+1)]
for i in range(M+1):
    assert sum(G[i])==(-1)**i*U[i]
    for j in range(i+1):
        for A,C in [(B,G),(G,B)]:
            assert sum(A[i][r]*C[r][j] for r in range(j,i+1))==int(i==j)
out=["m M1 M2 C"]+[f"{m} {U[m]} {V[m]} {K[m]}" for m in range(M+1)]
out+=["first six rows of inverse"]+[" ".join(map(str,line)) for line in G[:6]]
out+=["PASS 2091 direct sums, 40 recurrence rows and both 41 by 41 matrix products"]
print(*out[-7:],sep="\n")
