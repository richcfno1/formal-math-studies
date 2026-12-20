"""Independent exact checks of edge counts, determinants and individual moves."""
from math import gcd, factorial, comb


def omitted(t):
    edges={(0,1)}
    for i in range(2,7):
        edges.add((int(i>=4),i))
        edges.add((i,i+5))
    for i in range(t):
        edges.add((12+2*i,13+2*i))
    return edges


def matrix(t):
    n=12+2*t
    missing=omitted(t)
    return [[int((min(i,j),max(i,j)) not in missing)
             for j in range(n)] for i in range(n)]


def det(A):
    """Bareiss elimination with row pivoting and exact divisions."""
    b=[r[:] for r in A]
    n=len(b)
    prev=sign=1
    for i in range(n-1):
        j=next((a for a in range(i,n) if b[a][i]),None)
        if j is None:
            return 0
        if j!=i:
            b[i],b[j]=b[j],b[i]
            sign=-sign
        for u in range(i+1,n):
            for v in range(i+1,n):
                h=b[i][i]*b[u][v]-b[i][v]*b[u][i]
                assert h%prev==0
                b[u][v]=h//prev
        prev=b[i][i]
    return sign*b[-1][-1]


def first(n,l):
    return next(k for k in range(n//2) if gcd(n-2*k-1,l)==1)


def run(t,l):
    n=12+2*t
    m=matrix(t)
    actual=(sum(map(sum,m))-n)//2
    assert actual==comb(n,2)-n//2-5
    k=first(n,l)
    predicted=comb(n,2)-n//2-k
    D=det(m)
    assert abs(D)==n+1 and gcd(l,D)==1
    assert actual-predicted==t
    print(n,l,k,predicted,actual,D)
    return m


def basis(A,l):
    """Construct and execute a clearing sequence for each standard basis vector."""
    n=len(A)
    inv=pow(det(A),-1,l)
    for row in range(n):
        lights=[int(i==row) for i in range(n)]
        for col in range(n):
            minor=[r[:col]+r[col+1:] for i,r in enumerate(A) if i!=row]
            times=(-inv*(-1)**(row+col)*det(minor)) % l
            for _ in range(times):
                for v in range(n):
                    if A[v][col]:
                        lights[v]=(lights[v]+1)%l
        assert not any(lights)
    print(n,"basis states cleared using individual presses")


def main():
    print("n modulus k predicted constructed determinant")
    A=run(2,30030)
    basis(A,30030)
    for p in [17,19,23,29,31,37,41,43]:
        run((p-13)//2,factorial(p-1))
    print("PASS")


if __name__=="__main__":
    main()
