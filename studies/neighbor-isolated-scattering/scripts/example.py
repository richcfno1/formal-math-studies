"""Independent graph enumeration directly from ordinary adjacency masks."""
from itertools import combinations


def parts(g,T):
    while T:
        frontier=T & -T
        T ^= frontier
        U=frontier
        while frontier:
            x=frontier & -frontier
            frontier ^= x
            new=g[x.bit_length()-1] & T
            frontier |= new
            T ^= new
            U |= new
        yield U


def clique(g,P):
    X=P
    while X:
        v=X & -X
        X ^= v
        if g[v.bit_length()-1]&X!=X:
            return False
    return True


def values(g):
    n=len(g)
    all_vertices=(1<<n)-1
    dead=[0]*(1<<n)
    nis=vns=-n
    checks=0
    for S in range(1,1<<n):
        v=S & -S
        dead[S]=dead[S^v] | v | g[v.bit_length()-1]
        alive=all_vertices ^ dead[S]
        if not alive:
            continue
        comp=list(parts(g,alive))
        cluster=all(clique(g,P) for P in comp)
        if len(comp)==1 and not cluster:
            continue
        score=len(comp)-S.bit_count()
        if cluster:
            nis=max(nis,score)
        vns=max(vns,score)
        checks+=1
    assert 3 <= 3*nis+n
    assert 0 <= vns-nis <= (n-2)//3
    for S,mask in enumerate(dead):
        alive=all_vertices ^ mask
        if alive:
            score=sum(1 for P in parts(g,alive))-S.bit_count()
            assert 3*(score-nis)<=alive.bit_count()
    return nis,vns,checks


def labeled(n):
    edges=list(combinations(range(n),2))
    for mask in range((1<<len(edges))-1):
        g=[0]*n
        while mask:
            v=mask & -mask
            i,j=edges[v.bit_length()-1]
            g[i]|=1<<j
            g[j]|=1<<i
            mask^=v
        if next(parts(g,(1<<n)-1))==(1<<n)-1:
            yield g


def fan(h,m):
    n=h+6*m
    g=[0]*n
    for i,j in combinations(range(n),2):
        if i<h or ((i-h)//6==(j-h)//6 and j-i in (1,5)):
            g[i]|=1<<j
            g[j]|=1<<i
    return g


def main():
    graphs=strategies=cuts=0
    for n in range(3,7):
        data=[values(g) for g in labeled(n)]
        graphs+=len(data)
        strategies+=len(data)*(1<<n)
        cuts+=sum(c for _,_,c in data)
        print(n,len(data),"minimum NIS",min(a for a,_,_ in data),
              "maximum gap",max(b-a for a,b,_ in data))
    print("labeled graphs",graphs,"strategies",strategies,"nonempty cuts",cuts)
    for h,m in [(1,2),(2,2),(1,3)]:
        a,b,c=values(fan(h,m))
        assert (a,b)==(-m,m-1)
        print("h,m =",h,m,"NIS,VNS =",a,b,"nonempty cuts",c)


if __name__=="__main__":
    main()
