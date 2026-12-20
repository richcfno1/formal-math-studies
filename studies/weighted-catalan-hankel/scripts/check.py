"""Exact, independent Gaussian-integer tests of the journal formula.
No tridiagonalization is used. Each determinant uses pivoted Bareiss elimination.
"""
from math import comb

O=(0,0)
E=(1,0)
I=(0,1)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[0],-x[1]
def mul(x,y):return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def div(x,y):
    a,b=mul(x,(y[0],-y[1]))
    d=y[0]**2+y[1]**2
    assert d and a%d==0 and b%d==0
    return a//d,b//d

def det(M):
    n=len(M)
    sign=1
    prev=E
    for c in range(n-1):
        r=next((s for s in range(c,n) if M[s][c]!=O),None)
        if r is None:return O
        if r!=c:
            M[r],M[c]=M[c],M[r]
            sign*=-1
        pivot=M[c][c]
        for i in range(c+1,n):
            for j in range(c+1,n):
                M[i][j]=div(add(mul(pivot,M[i][j]),neg(mul(M[i][c],M[c][j]))),prev)
        prev=pivot
    return mul((sign,0),M[-1][-1])

def terms(a,b,w,n):
    f=[O,E]
    powers=[E,w]
    for j in range(2,2*n+1):
        f.append(add(mul(a,f[-1]),mul(b,f[-2])))
        powers.append(mul(w,powers[-1]))
    out=[]
    for j in range(2*n+1):
        v=O
        for r in range(1,j+1):
            q,m=divmod(r*comb(2*j-r,j-r),2*j-r)
            assert m==0
            v=add(v,mul((q,0),mul(powers[r],f[r])))
        out.append(v)
    return out

def test(a,b,w,n):
    t=terms(a,b,w,n)
    val=[]
    for k in range(n+1):
        val.append(det([t[i:i+k+1] for i in range(k+1)]))
    c=add((2,0),mul(mul(w,w),b))
    u,v,p=O,E,w
    for d in val:
        assert d==neg(mul(p,u))
        u,v,p=v,add(mul(c,v),neg(u)),mul(p,w)
    return val

def main():
    lines=[]
    total=0
    for k in (0,1,2,3,10,257,10**6+3):
        val=test((k,0),E,I,20)
        x,y=O,E
        for n,d in enumerate(val):
            assert x==d and (d==O)==(n%3==0)
            x,y=y,add(mul(I,y),x)
        total+=len(val)
        lines.append(f"k={k}, indices 0..20, first five {val[:5]}")
    for a in [O,E,(2,-3)]:
        for b in [O,E,(-1,0),(-4,0),(2,1)]:
            for w in [O,E,I,(1,2)]:
                total+=len(test(a,b,w,10))
    lines.append(f"PASS. {total} exact determinants, including zero weights and singular matrices.")
    print("\n".join(lines))

if __name__=="__main__":main()
