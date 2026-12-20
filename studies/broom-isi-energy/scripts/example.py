"""Independent exact check by determinant interpolation on the full matrices."""
from fractions import Fraction as Q
from math import lcm
from itertools import combinations


def actual(q,a,t):
    n=q*(a+t)
    edges=list(combinations(range(q),2))
    for i in range(q):
        edges.extend((i+q*(p-1),i+q*p) for p in range(1,t))
        edges.extend((i+q*(t-1),i+q*p) for p in range(t,t+a))
    degree=[0]*n
    for x,y in edges:
        degree[x]+=1
        degree[y]+=1
    mat=[[Q(0)]*n for _ in range(n)]
    for x,y in edges:
        mat[x][y]=mat[y][x]=Q(degree[x]*degree[y],degree[x]+degree[y])
    return mat


def det_shifted(A, x):
    """Bareiss determinant of xI-A with exact integer pivots."""
    n=len(A)
    d=lcm(*(a.denominator for row in A for a in row))
    M=[[int(d*((x if i==j else 0)-a)) for j,a in enumerate(row)] for i,row in enumerate(A)]
    last,sign=1,1
    for k in range(n-1):
        p=next((i for i in range(k,n) if M[i][k]),None)
        if p is None:return 0
        if p!=k:
            sign=-sign
            M[p],M[k]=M[k],M[p]
        pivot=M[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                v,r=divmod(M[i][j]*pivot-M[i][k]*M[k][j],last)
                assert r==0
                M[i][j]=v
        last=pivot
    return Q(sign*M[-1][-1], d**n)


def factor(t,c,x):
    if t==2:return (x*x-5*Q(6,7)**2)*(x-c)-Q(30,11)**2*x
    return (x*x-4*Q(5,6)**2)*(x*(x-c)-Q(10,7)**2)-Q(10,7)**2*x*(x-c)


def bounds(t):
    A=actual(5,7-t,t)
    for x in range(-17,19):
        f=x**(5*(6-t))*factor(t,10,x)*factor(t,Q(-5,2),x)**4
        assert det_shifted(A,x)==f
    print(f"B(5,{7-t},{t}): full polynomial verified at 36 points")
    starts={2:[[-2245,1527,10716],[-4512,-740,2751]],
            3:[[-2233,-117,2144,10204],[-3318,-1877,396,2298]]}
    lo=hi=0
    for (c,m),rows in zip([(10,1),(Q(-5,2),4)],starts[t]):
        assert len(rows)==t+1 and all(a+1<b for a,b in zip(rows,rows[1:]))
        for p in rows:
            a,b=Q(p,1000),Q(p+1,1000)
            assert a*b>0 and factor(t,c,a)*factor(t,c,b)<0
            lo+=m*min(abs(a),abs(b))
            hi+=m*max(abs(a),abs(b))
    print("Energy between",lo,"and",hi)
    return lo,hi


if __name__=="__main__":
    diff=bounds(2)[0]-bounds(3)[1]
    assert diff==Q(227,1000)
    print("Certified lower bound on the drop:",diff)
