"""Independent finite checks, using integer bit masks and graph flood fill."""
from itertools import combinations
from functools import cache

def bits(m):
    while m:
        x=m & -m
        yield x
        m-=x

def board(n,edges,goals):
    allcells=(1<<n)-1
    adj={1<<i:0 for i in range(n)}
    for i,j in edges:
        adj[1<<i]|=1<<j
        adj[1<<j]|=1<<i
    def reach(s,a):
        todo=s&a
        seen=0
        while todo:
            i=todo & -todo
            seen|=i
            todo=(todo|adj[i]) & s & ~seen
        return seen
    def win(s):
        return any(reach(s,a)&b for a,b in goals)
    def check(s,rim,d,c):
        y=reach(s,rim)
        cover=rim
        for i in bits(y):
            cover|=adj[i]
        assert (cover|s)==allcells
        assert n+(d-c)*(s&rim).bit_count()<=rim.bit_count()+d*s.bit_count()
    return allcells,adj,win,check

def census(B,rim,d,c):
    allcells,adj,win,check=B
    assert win(allcells)
    assert all((adj[x] & ~rim).bit_count()<=c for x in bits(rim))
    assert all(adj[x].bit_count()<=d+1 for x in bits(allcells ^ rim))
    @cache
    def terminal(s):
        return win(s) or s==allcells
    @cache
    def ult(s):
        return not terminal(s) and any(terminal(s|x) for x in bits(allcells^s))
    penults=[]
    for s in range(allcells+1):
        if not terminal(s) and all(ult(s|x) for x in bits(allcells^s)):
            penults.append(s)
            check(s,rim,d,c)
    return penults

def graphs():
    cases=total=0
    for n in range(2,6):
        pairs=list(combinations(range(n),2))
        for m in range(1<<len(pairs)):
            edges=[e for i,e in enumerate(pairs) if (m>>i)&1]
            for a,b in pairs:
                B=board(n,edges,[(1<<a,1<<b)])
                allcells,adj,win,_=B
                if not win(allcells):
                    continue
                rim=(1<<a)|(1<<b)
                c=max((adj[x]&~rim).bit_count() for x in bits(rim))
                d=max([1]+[adj[x].bit_count()-1 for x in bits(allcells^rim)])
                cases+=1
                total+=len(census(B,rim,d,c))
    print("Labelled graph and goal cases:",cases,"penults checked:",total)

def grid(n):
    cells=[(x,y) for y in range(n) for x in range(n)]
    edges=[(i,j) for i,j in combinations(range(n*n),2)
           if sum(abs(a-b) for a,b in zip(cells[i],cells[j]))==1]
    def side(k,val):
        return sum(1<<i for i,p in enumerate(cells) if p[k]==val)
    goals=[(side(k,0),side(k,n-1)) for k in range(2)]
    rim=goals[0][0]|goals[0][1]|goals[1][0]|goals[1][1]
    B=board(n*n,edges,goals)
    if n<=4:
        result=census(B,rim,3,1)
        print(f"Grid {n}: {len(result)} penults, sizes {sorted(set(s.bit_count() for s in result))}")
        assert bool(result)==(n>1)
    if n<4:
        return
    allcells,_,win,check=B
    def safe(s):
        return not win(s) and not any(win(s|x) for x in bits(allcells^s))
    s=sum(1<<i for i,(x,y) in enumerate(cells)
          if y%3==0 and (x+2<n if y%6==0 else x>=2))
    assert safe(s)
    for x in bits(allcells^s):
        if safe(s|x):
            s|=x
    assert safe(s)
    assert all(any(win(s|x|y) for y in bits(allcells^(s|x))) for x in bits(allcells^s))
    check(s,rim,3,1)
    for i,(x,y) in enumerate(cells):
        if (s>>i)&1:
            assert x<2 or x+2>=n or y%3==0 or y+2>=n
    assert s.bit_count()<=n*((n+2)//3)+6*n
    print(f"Grid {n}: seed extension size {s.bit_count()}, boundary {(s&rim).bit_count()}")
    if n==10:
        for y in range(n):
            print(" ".join("#" if s&(1<<(x+n*y)) else "." for x in range(n)))

if __name__=="__main__":
    graphs()
    for n in range(1,17):
        grid(n)
    print("PASS. All finite checks completed.")
