"""Reconstruct optimal odd rectangular grids. No solver or third-party libraries required."""
from collections import Counter
from math import isqrt
from functools import cache
import sys

def vertical(i):return False

def turn(a):return lambda i:not a(i)
def shift(a,k):return lambda i:a(i+k)

# In local coordinates each color runs in the positive coordinate directions.
# None means absent. The pair gives the two horizontal flags (in,out).
def run(active,d,t):return (d(t),d(t+1)) if active else None

def plain(w,h,n,a,c):
    def flag(t):
        if t<n:return a(t)
        if t>w+h-1-n:return c(w+h-1-t)
        return w>n
    return lambda x,y:run(True,flag,x+y)

def bands(r,s,k,l,a,b,c,old):
    p=r+s
    w,h=p+k,p+l
    def rm(t):
        if t<r:return a(t)
        if p<=t<w+s:return True
        if t>w+h-1-r:return c(w+h-1-t)
        return False
    def bm(t):return b(t) if t<s else t<s+k
    f,g=old
    def red(x,y):
        if x<p and y>=s+k:return f(x,y-s-k)
        return run(x<r or y>=s,rm,x+y)
    def blue(x,y):
        if x>=k and y>=s+k:return g(x-k,y-s-k)
        return run(x<s+k and (x>=k or y<s),bm,x+y)
    return red,blue

def rotated(w,h,old):
    f,g=old
    def red(x,y):
        t=f(w-1-y,h-1-x)
        if t is not None:return (not t[1],not t[0])
    def blue(x,y):
        t=g(y,x)
        if t is not None:return (not t[0],not t[1])
    return red,blue

branches=Counter()
def solve(r,s,k,l,a=vertical,b=vertical,c=vertical):
    w=r+s+k
    h=r+s+l
    delta=r*s-k*l
    assert min(r,s,k,l,delta)>=0 and (delta==0 or delta<k+s)
    if not r or not s:
        branches['base']+=1
        off=lambda x,y:None
        return (plain(w,h,r,a,c),off) if r else (off,plain(w,h,s,b,vertical))
    if delta>=s:
        branches['frame']+=1
        f,g=solve(r-1,s,k,l,shift(a,1),b,shift(c,1))
        def red(x,y):
            if x==0 and y==h-1:return False,True
            if x==0:return y<r and a(y),y+1<r and a(y+1)
            if y==h-1:return w-x>=r or c(w-x),w-1-x>=r or c(w-1-x)
            return f(x-1,y)
        def blue(x,y):
            if x==w-1:return None
            if y==h-1:
                t=g(x,y-1)
                if t is not None and not t[1]:return False,False
                return None
            return g(x,y)
        return red,blue
    if k<=r and s<=l:
        branches['red']+=1
        old=solve(r-k,s,k,l-s,lambda i:i+s+k<r and a(i+s+k),vertical,shift(c,k))
        return bands(r,s,k,l,a,b,c,old)
    if k<=s and r<=l:
        branches['blue']+=1
        old=solve(r,s-k,k,l-r,vertical,lambda i:i+r+k<s and b(i+r+k),c)
        return bands(s,r,k,l,b,a,vertical,old[::-1])[::-1]
    branches['transpose']+=1
    assert l<=r and s<=k
    old=solve(r-l,s,k-s,l,shift(a,l),turn(vertical),lambda i:i+s+l>=r or c(i+s+l))
    inner=rotated(r+k-l,r+s,old)
    return rotated(h,w,bands(r,s,l,k,turn(c),turn(b),turn(a),inner))

def optimum(w,h):
    rad=w*w-w*h+h*h
    k=(w-2*h+isqrt(4*rad))//3
    assert k>=0 and 4*k*(h-w+k)<=(w-k)**2
    assert 4*(k+1)*(h-w+k+1)>(w-k-1)**2
    return k

def construct(W,H):
    assert 1<=W<=H and W%2==H%2==1
    w,h=(W+1)//2,(H+1)//2
    k=optimum(w,h)
    p=w-k
    r=p//2 if k else p
    s=p-r
    l=r*s//k if k else h-p
    assert h<=p+l
    fields=solve(r,s,k,l)
    seg=[]
    for blue,f in enumerate(fields):
        def X(x):return 2*w-1-x if blue else x
        for y in range(h):
            for x in range(w):
                t=f(x,y)
                if y==0 and x<(s if blue else r):
                    assert t is not None and not t[0]
                    continue
                dx,dy=(0,0) if t is None else (1,0) if t[0] else (0,1)
                seg.append((X(2*(x-dx)+1),2*(y-dy)+1,X(2*x),2*y))
    return seg

def check(W,H,seg):
    w,h=(W+1)//2,(H+1)//2
    p=w-optimum(w,h)
    pts,cells,rows=set(),set(),Counter()
    for a,b,c,d in seg:
        assert abs(a-c)==abs(b-d)==1
        for x,y in [(a,b),(c,d)]:
            assert 0<=x<=W and 0<=y<=H and (x,y) not in pts
            pts.add((x,y))
        x,y=min(a,c),min(b,d)
        assert (x,y) not in cells and not (x%2 and y%2)
        cells.add((x,y))
        rows[y]+=1
    assert all(rows[y]==(p if y%2 else 2*w-p) for y in range(H))
    assert len(seg)==2*w*h-p
    return len(seg)

@cache
def transfers(n):
    out=set()
    def walk(x,top,bot):
        if x==n:
            out.add((top,bot));return
        walk(x+1,top,bot)
        for a,b in [(1<<x,2<<x),(2<<x,1<<x)]:
            if not(a&top or b&bot):walk(x+1,top|a,bot|b)
    walk(0,0,0)
    return out

def exact(n,m):
    # Optimize unrestricted unit diagonals, allowing both cell orientations.
    res={0:0}
    for y in range(1,m+1):
        tab={}
        for a,b in transfers(n):
            best=max(v for p,v in res.items() if not p&a)+a.bit_count()
            tab[b]=max(tab.get(b,0),best)
        res=tab
        if y%2 and n<=y:yield y,max(res.values())

def main():
    if len(sys.argv)==3:
        n,m=map(int,sys.argv[1:])
        edges=construct(n,m)
        check(n,m,edges)
        print('x1,y1,x2,y2')
        for a in edges:print(*a,sep=',')
        return
    count=0
    report=[]
    for n in range(1,10,2):
        vals=list(exact(n,41))
        for m,v in vals:
            assert check(n,m,construct(n,m))==v
            count+=1
        report.append(f"width {n}, heights {n}..41 by 2, optima "+' '.join(str(v) for _,v in vals))
    report.append(f"Unrestricted transfer checks {count}")
    nboards=nsegments=0
    for w in range(1,86,2):
        for h in range(w,108,2):
            nboards+=1
            nsegments+=check(w,h,construct(w,h))
    for w,h in [(11,21),(29,35),(47,61),(85,107),(101,393),(99,751),(117,149)]:
        report.append(f"{w} by {h} : {check(w,h,construct(w,h))} segments")
    report.append(f"Recursive calls {sorted(branches.items())}")
    report.append(f"PASS {nboards} boards {nsegments} segments plus seven examples")
    print(*report,sep='\n')
if __name__=='__main__':main()
