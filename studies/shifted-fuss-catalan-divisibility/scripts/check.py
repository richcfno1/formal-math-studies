"""Independent finite checks by exact binomials and Legendre valuations."""
from math import comb,factorial
def factorint(n):
    factors={}
    p=2
    while p*p<=n:
        while n%p==0:
            factors[p]=factors.get(p,0)+1
            n//=p
        p+=1
    if n>1:factors[n]=1
    return factors

def vp_fact(m,p):
    v=0
    while m:
        m//=p
        v+=m
    return v

def divides(a,n,d):
    for p,e in factorint(d).items():
        if vp_fact(a*n,p)-vp_fact(n,p)-vp_fact((a-1)*n,p)<e:
            return False
    return True

def first(b,k,h,A):
    M=factorial(A-1)*(b+k)*h
    for t in range(1,200001):
        n=M*t-1
        d=h*(b*n-k)
        if n<=0 or d<=0:continue
        if all(divides(a,n,d) for a in range(2,A+1)):
            if n<=30000:
                assert all(comb(a*n,n)%d==0 for a in range(2,A+1))
            print(b,k,h,A,n,d,M)
            return n
    raise ValueError((b,k,h,A))
if __name__=="__main__":
    print("b k h A n d M")
    for t in [(1,0,1,2),(2,1,1,3),(3,2,1,4),(2,1,2,4),(5,3,2,4),(7,0,1,5)]:
        first(*t)
    from fractions import Fraction as F
    from math import prod
    s=(191,307,311)
    P=prod(s)
    n=(3*P+1)//2
    print("p p^3 n%p^3 2n%p^3 3P/p^3")
    for p,target in zip(s,(8,2,2)):
        assert factorint(p)=={p:1} and p%4==3
        v=F(3*P,p**3)
        assert abs(v-(F(target)-F(1,8)))<F(1,16)
        assert all(n%p**3+(j*n)%p**3>=p**3 for j in (1,2))
        print(p,p**3,n%p**3,(2*n)%p**3,round(float(v),6))
    assert n==27354161 and (n+1)%6==0 and 2*n-1==3*P
    assert divides(2,n,2*n-1) and divides(3,n,2*n-1)
    print("PASS")
