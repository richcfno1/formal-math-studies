"""Independent coefficient checks using only exact arithmetic and formula (1)."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import re

def product(*polys):
    p = [1]
    for q in polys:
        t = [0]*(len(p)+len(q)-1)
        for i,a in enumerate(p):
            for j,b in enumerate(q):
                t[i+j]+=a*b
        p=t
    return p
def total(*polys):
    return [sum(p[i] for p in polys if i<len(p)) for i in range(max(map(len,polys)))]

def row(n):
    p=[sum(Q(comb(n,k)*comb(n+k,k)*comb(k,j),2*k-1)
           for k in range(j,n+1)) for j in range(n+1)]
    assert all(a.denominator==1 for a in p)
    return list(map(int,p))

def evaluate(p,t):
    return sum(a*t**i for i,a in enumerate(p))
def main():
    cache=[row(i) for i in range(15)]
    src=(Path(__file__).resolve().parents[1]/"lean"/"Initial.lean").read_text("utf8")
    rows=re.findall(r"^\| (\d+) => \[([0-9,]+)\]$",src,re.M)
    assert len(rows)==14
    for n,s in rows:
        assert list(map(int,s.split(",")))==cache[int(n)]
    assert [cache[i][0] for i in range(7)]==[-1,1,7,25,87,329,1359]
    print("Direct expression agrees with 14 coefficient lists.")
    for i in range(4,12):
        a,b,c,d=cache[i:i+4]
        p=total(product([2],a,c,c),product([-1],b,b,c),product([-1],d,a,b))
        assert min(p)>0
        print("Strict concavity at",i,"degree",len(p)-1,"minimum coefficient",min(p))
        if i==4:
            assert (p[0],p[-1])==(2491152,1344)
        if i<10:
            continue
        z=[6,4]
        k=(i+1)*(i+2)
        j=k*(i+3)
        der=total(product(a,c),product([-1],b,b))
        sec=product(z,total(product(a,c,d),product(b,c,c),product([-2],b,b,d)))
        for test in (total(product([5],b),product([-4],z,a)),der,
                    total(product([4],b,c),product([-k],z,der)),sec,
                    total(product([20],b,c,d),product([-j],sec))):
            assert min(test)>=0
        print("Initial bounds verified at",i)
    for i,l,r,m in [(1,4,8,8),(2,1,2,6),(3,Q(1,32),Q(1,16),1)]:
        a,b,c,d=cache[i:i+4]
        p=total(product(a,c,c,c),product([-1],b,b,b,d))
        assert max(p[:m])<0<min(p[m:]) and len(p)==4*i+7
        assert evaluate(p,l)<0<evaluate(p,r)
        print("Gap",i,"changes sign in",(1+l,1+r),"coefficients",p)
    print("PASS. 8 concavity tests, 10 initialization bounds and 3 root intervals.")
if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use Python without the -O flag.")
    main()
