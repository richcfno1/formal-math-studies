"""Exact finite distributions from the recurrences in the technical note, independent of Lean."""
from collections import Counter
from functools import cache
from fractions import Fraction as F
from itertools import product

def push(mu,x,r,length):
    out=Counter()
    q=1 if x else 2
    for u,c in mu.items():
        v=tuple(u[(j+r)*q//3-r*q//3] ^ int((j+r)%3==q) for j in range(length))
        out[v]+=c
    return out

@cache
def T(m):
    if m==1:return Counter({(0,):F(1,2),(1,):F(1,2)})
    if m==2:return Counter({w:F(3 if w[0]==w[1] else 2,10) for w in product(range(2),repeat=2)})
    if m==3:
        z=push(T(2),False,0,m)+push(T(2),False,2,m)
        y=push(z,False,1,m)
        return Counter({u:(3*z[u]+y[u])/8 for u in z.keys()|y.keys()})
    a=T(2*m//3+1)
    z=sum((push(a,False,r,m) for r in range(3)),Counter())
    return Counter({u:v/3 for u,v in z.items()})

def X(m):
    z=sum((push(T(m),True,r,m) for r in range(3)),Counter())
    return Counter({u:v/3 for u,v in z.items()})

def D(m):
    if m<3:return 10
    if m==3:return 80
    return 3*D(2*m//3+1)

def check():
    for m in range(1,49):
        for fun,factor,x in [(T,1,False),(X,3,True)]:
            u=fun(m)
            assert all((factor*D(m))%v.denominator==0 for v in u.values())
            assert sum(u.values())==1
            assert all(v>0 and u[k[::-1]]==u[tuple(1-z for z in k)]==v for k,v in u.items())
            if m>1:
                a=Counter()
                for k,v in u.items():a[k[:-1]]+=v
                assert a==fun(m-1)
            eq=sum((push(T(m),x,r,m) for r in range(3)),Counter())
            assert eq==Counter({k:3*v for k,v in u.items()})
        if m<=8 or m%8==0: print(m,len(T(m)),len(X(m)),D(m))
    print("T(3)",T(3))
    print("X(3)",X(3))
    assert X(2)[(0,0)]==F(1,10) and X(2)[(0,1)]==F(4,10)
    print("PASS: 96 exact distributions, width 1 through 48.")

if __name__=="__main__":check()
