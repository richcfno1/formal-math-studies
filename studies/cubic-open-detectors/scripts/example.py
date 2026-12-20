"""Exact verification by plain integer masks, independently of Lean's walk criterion."""
from itertools import combinations,product
from collections import Counter


def graph(shift):
    N=[0]*56
    for i,row in enumerate(shift):
        for j,x in enumerate(row):
            if i==j:
                continue
            for k in range(7):
                a,b=7*i+k,28+7*j+(k+x)%7
                N[a]|=1<<b
                N[b]|=1<<a
    return N


def distances(N,x):
    D={x:0}
    Q=[x]
    for u in Q:
        for y in range(56):
            if (N[u]>>y)&1 and y not in D:
                Q.append(y)
                D[y]=D[u]+1
    return D


def det(N,missing):
    seen=[row & ~missing for row in N]
    if any(x.bit_count()<2 for x in seen):
        return False
    for i,x in enumerate(seen):
        for j in range(i):
            y=seen[j]
            if (x & ~y).bit_count()<2 and (y & ~x).bit_count()<2:
                return False
    return True


def main():
    W=[[0,0,0,0],[0,0,0,1],[0,0,0,3],[3,2,0,0]]
    N=graph(W)
    assert all(x.bit_count()==3 for x in N)
    assert all((x&y).bit_count()<=1 for x,y in combinations(N,2))
    print("edges", sum(x.bit_count() for x in N)//2)
    D=[distances(N,z) for z in range(56)]
    assert all(len(d)==56 and max(d.values())==5 for d in D)
    print("distance histogram",Counter(tuple(sorted(Counter(d.values()).items())) for d in D))
    print("distance five from 0",sorted(k for k,v in D[0].items() if v==5))
    for size in range(4):
        total=good=0
        for missing in combinations(range(56),size):
            total+=1
            mask=sum(1<<x for x in missing)
            ok=det(N,mask)
            assert ok==(len({x//28 for x in missing})==size)
            good+=ok
        print(f"omitted {size}: {good} valid of {total}")
    # Any legal larger omission would contain a legal triple, by monotonicity.


def reproduce():
    """Generate the shifts after fixing all seven edges on a spanning tree."""
    ok=[]
    for a,b,c,d,e in product(range(7),repeat=5):
        W=[[0,0,0,0],[0,0,0,a],[0,b,0,c],[d,e,0,0]]
        N=graph(W)
        for x in [0,7,14,21,28,35,42,49]:
            if any((N[x]&N[y]).bit_count()>1 for y in range(56) if x!=y):
                break
            # two and four steps from each representative
            layer=1<<x
            for _ in range(4):
                layer=union(N,layer)
                if not layer:break
            if layer.bit_count()!=28:break
        else:ok.append((a,b,c,d,e))
    print("working normalized matrices",len(ok),"first",ok[0])
    assert ok[0]==(1,0,3,3,2)


def union(N,layer):
    new=0
    while layer:
        bit=layer & -layer
        new|=N[bit.bit_length()-1]
        layer^=bit
    return new


if __name__=="__main__":
    main()
    reproduce()
