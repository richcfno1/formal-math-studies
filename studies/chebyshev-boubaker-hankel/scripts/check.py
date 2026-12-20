"""Exact, independent finite check via direct inversion and Bareiss elimination."""
from math import comb

def entry(i,j,r,s):
    def term(t):
        if t<0 or t%2:
            return 0
        return (-1)**(t//2)*comb(t//2+j,j)
    return term(i-j)+r*term(i-j-1)+s*term(i-j-2)

def diagonals(r,s,n):
    rows=[]
    for i in range(n+1):
        coeff=[entry(i,k,r,s) for k in range(i)]
        rows.append([-sum(coeff[k]*rows[k][j] for k in range(j,i)) for j in range(i)]+[1])
    return [sum(rows[i-k][k] for k in range(i//2+1)) for i in range(n+1)]

def det(a):
    n=len(a)
    m=1
    sign=1
    for i in range(n-1):
        pivot=next((p for p in range(i,n) if a[p][i]),None)
        if pivot is None:
            return 0
        if pivot!=i:
            a[i],a[pivot]=a[pivot],a[i]
            sign=-sign
        for j in range(i+1,n):
            for k in range(i+1,n):
                t=a[i][i]*a[j][k]-a[j][i]*a[i][k]
                a[j][k],rem=divmod(t,m)
                assert rem==0
        m=a[i][i]
    return sign*a[-1][-1]

def test(r,s,n):
    a=diagonals(r,s,2*n)
    d=[]
    for i in range(n+1):
        ans=det([a[j:j+i+1] for j in range(i+1)])
        want=[1,2-s,-s,-1][i] if i<4 else 0
        assert ans+(r*r-2)*(d[i-2] if i>=2 else 0)+(d[i-4] if i>=4 else 0)==want
        d.append(ans)
    if r*r==1:
        assert d[12:]==d[:-12] and all(d[k:]!=d[:-k] for k in range(1,12))
    if r==0 and s==1:
        assert set(d)=={1}
    return a,d

def main():
    out=[]
    count=zeros=0
    for r in range(-7,8):
        for s in range(-9,10):
            a,d=test(r,s,24)
            count+=len(d)
            zeros+=d.count(0)
            if (r,s) in [(-1,-1),(-2,-3),(1,2),(0,1)]:
                out.append(f"r={r} s={s} diagonals {a[:11]}\nHankel {d}")
    out.append(f"PASS. {count} exact determinants, including {zeros} singular matrices.")
    t="\n".join(out)+"\n"
    print(t)

if __name__=="__main__":
    main()
