"""Independent arithmetic checks for examples and finite claims in the technical note."""
from pathlib import Path
from math import comb
from fractions import Fraction as Q
import re
here=Path(__file__).resolve().parents[1]
def require(b,msg):
    if not b: raise SystemExit(msg)
def report():
    C=[comb(2*j,j)//(j+1) for j in range(103)]
    F=[0,1]
    while len(F)<103: F.append(F[-1]+F[-2])
    A=[sum(comb(n,k)*C[n-k]*F[k] for k in range(n+1)) for n in range(103)]
    require(A[:8]==[0,1,3,11,43,180,790,3590],"first terms")
    rows=[]
    for n in range(1,101):
        p=A[n]*A[n+2]-A[n+1]**2
        q=A[n+1]**2-(n+1)*p
        require(min(p,q)>0,f"comparison {n}")
        if n>=50:
            require(abs(Q(n*n*p,A[n+1]**2)-Q(3,2))<=Q(100,n),"effective bound")
        if n<=5: rows.append(f"| {n} | {p} | {q} |")
    require(5*36**4*7**36<11**36 and 50**5*7**50<11**50,"thresholds")
    text=(here/"writeup"/"main.md").read_text("utf8")
    require(all(row in text for row in rows),"difference table")
    require([int(i) for i in re.findall(r"\\qquad \((\d+)\)",text)]==list(range(1,12)), "equations")
    print("The difference table, arithmetic through 100 and equation numbers agree.")
if __name__=="__main__":
    report()
