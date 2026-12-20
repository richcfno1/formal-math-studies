"""Independent exhaustive Boolean block checks and witness checks."""
from pathlib import Path
from itertools import product
import re
here=Path(__file__).resolve().parents[1]

def require(c,detail):
    if not c:
        raise SystemExit(detail)

def X(n):
    s=0
    while n:
        q,r=divmod(n,3)
        n=2*q
        s+=r
    return s%2

def t(n):
    return X(2*n)

def template(w,bits):
    if w is t:
        a,b,c,d=bits
        return (a,a,1-a,1-b,1-b,1-c,c,c,d)
    a,b=bits
    return (a,1-a,a,a,1-a,a,1-b,b,1-b)

def witnesses():
    text=(here/"writeup"/"main.md").read_text("utf8")
    rows=[tuple(map(int,row)) for row in re.findall(r"^\| (\d+) \| (\d+) \| (\d+) \|$", text, re.M)]
    require(len(rows)==19,"table length")
    trows=[tuple(map(int,row)) for row in re.findall(r"\((\d+),(\d+),(\d+)\)",text)]
    require(len(trows)==8,"eight witnesses")
    return rows[:6],trows,rows[6:]

def run():
    small,trows,xrows=witnesses()
    require([row[0] for row in small]==[p for p in range(1,10) if p%3],"reduced set")
    for w,k,col,rows in [(t,4,1,trows),(X,2,2,xrows)]:
        for j in range(2000):
            require(tuple(w(9*j+i) for i in range(9))==template(w,[t(k*j+i) for i in range(k)]),j)
        checks=0
        for bits in product((0,1),repeat=3*k):
            y=sum((template(w,bits[k*i:k*(i+1)]) for i in range(3)),())
            for row in small:
                p,h=row[0],row[col]
                for r in range(9):
                    require(r+p+h<len(y),"window overrun")
                    require(y[r:r+h+1]!=y[r+p:r+p+h+1],(w,p,r,bits))
                    checks+=1
        for p,m,i in rows:
            require(all(w(i+j)==w(i+j+p) for j in range(m)) and w(i+m)!=w(i+m+p),(p,m,i))
        print(w.__name__,checks,"local tests,",len(rows),"witnesses")
    direct={p:h for p,h,_ in small if p<=h}
    for p in range(3,100,3):
        q=2*p//3
        if q in direct:
            direct[p]=(3*direct[q]+1)//2
    require(direct=={p:m for p,m,i in trows},"t table")
    second={p:h for p,_,h in small if p<=h}
    second.update({3*p:3*m for p,m in direct.items()})
    require(second=={p:m for p,m,i in xrows},"X table")
    require("".join(map(str,map(X,range(18,33))))=="101"*5,"fifth power")
    print("Descent tables and witness values agree.")
if __name__=="__main__":
    run()
