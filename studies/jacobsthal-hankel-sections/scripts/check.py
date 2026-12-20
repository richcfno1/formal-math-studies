"""Rebuild the grid, form exact Hankel determinants and divide both polynomials."""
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


def coefficients(top,n):
    h=[]
    for j in range(n+1):
        h.append((top[j] if j<len(top) else 0)-
                 sum(c*h[j-3*k] for k,c in enumerate((4,6,4,1),1) if j>=3*k))
    return h

N=60
grid={}
for i in range(2*N+4):
    for j in range(2*N+1):
        grid[i,j]=int(i==j==0)+grid.get((i-3,j),0)+3*grid.get((i-1,j-1),0)+grid.get((i,j-3),0)
s=[grid[j+3,j] for j in range(2*N+1)]
assert s==[sum(comb(2*i+3,i) for i in range(j+1)) for j in range(2*N+1)]
P=[1,-9,-9,-5,54,-11,-5,-9,-3,1,0,1]
a=coefficients(P,N)
b=coefficients(P[:-1]+[-1],N)
lines=['n   determinant   printed   corrected   printed_minus_true']
for n in range(N+1):
    d=determinant([[s[i+j] for i in range(n+1)] for j in range(n+1)])
    t,r=divmod(n,3)
    z=[(2*t+1)**2,9*comb(2*t+3,3),-(2*t+3)**2][r]
    assert d==b[n]==(-1)**n*z
    assert (d!=a[n])==(n>=11 and r==2)
    assert a[n]-d==(-1)**(n+1)*2*comb(t,3)*(r==2)
    lines.append(f'{n}   {d}   {a[n]}   {b[n]}   {a[n]-d}')
lines.append('PASS. Source grid through index (123,120) and exact determinants for 0 <= n <= 60.')
print(lines[12],lines[-1],sep="\n")
