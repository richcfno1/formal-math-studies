"""Independent finite checks of the local automaton and run representation."""
from itertools import product, combinations
from collections import Counter,defaultdict

log=[]
def msg(line):
    print(line); log.append(line)

def slots():
    word="0102101"+"0120121"
    def after(x,d):
        if (x%7)+d < 7:return [x+d]
        j=(x+d)%7
        return [j,7+j]
    V={(i,j) for i in range(14) for j in range(14) if word[i]==word[j]}
    E=defaultdict(set)
    for i,j in V:
        for d in range(3):
            for p,q in product(after(i,d),after(j,2-d)):
                if (p,q) in V:E[i,j].add((p,q))
    def anchored(U):
        return sorted((i,j) for i,j in U if i%7==3)
    U=V
    for t in range(3):
        msg(f"Radius {t}, {len(U)} viable pairs. Anchor candidates {anchored(U)}")
        if t==2:break
        left={p for p in U if E[p] & U}
        right={q for p in U for q in E[p]}
        U=left & right
    assert anchored(U)==[(3,3),(10,10)]
    for p in (3,10):
        assert len(set(word[p-1:p+2]))==3
        assert word[p]!=word[p+2] and word[p]!=word[p-2]
    msg(f"Verified {len(V)} equal-color pairs and {sum(map(len,E.values()))} transitions.")

def twins(w):
    n=len(w)
    for m in range(n//2+1):
        byword=defaultdict(list)
        for F in combinations(range(n),m):
            byword[tuple(w[i] for i in F)].append(F)
        for L in byword.values():
            for F in L:
                for G in L:
                    if set(F).isdisjoint(G):
                        yield F,G

def check_record(w,f,g):
    runs=[]; idx=[]
    for x in w:
        if not runs or x!=runs[-1]:runs.append(x)
        idx.append(len(runs)-1)
    pairs=[(min(i,j),max(i,j)) for i,j in zip(f,g)]
    E=Counter((idx[i],idx[j]) for i,j in pairs)
    L=sorted(E)
    assert list(E)==L
    assert all(i<=j and runs[i]==runs[j] for i,j in L)
    for (x,y),(u,v) in zip(L,L[1:]):
        assert x<=u and y<=v and x+y+2<=u+v
    assert len(L)<=len(runs)
    omission=Counter(idx[i] for i in set(range(len(w)))-set(f)-set(g))
    for i in range(len(runs)-1):
        degree=sum((int(x==i)+int(y==i))*a for (x,y),a in E.items())
        assert degree+omission[i]==idx.count(i)
    assert sum(omission.values())==len(w)-2*len(f)
    A=[0]+[x+3 for x,y in L]+[len(runs)+6]
    B=[0]+[y+3 for x,y in L]+[len(runs)+6]
    D=[x+y for x,y in zip(A,B)]
    faults=set()
    for j in range(len(L)+1):
        d=D[j+1]-D[j]-2
        assert d>=0
        if d:
            zone=range(max(0,A[j]-4),A[j+1]+5)
            assert len(zone)<=12*d
            faults.update(zone)
    assert len(faults)<=24*(len(runs)-len(L))+120

def all_small():
    count=traces=0
    worst=[]
    for n in range(8):
        mx=0
        for w in product("012",repeat=n):
            count+=1
            best=0
            for f,g in twins(w):
                check_record(w,f,g)
                traces+=1
                best=max(best,len(f))
            mx=max(mx,n-2*best)
        worst.append(mx)
    assert max(len(f) for f,g in twins("01220212"))==3
    msg(f"All {count} ternary words of lengths 0..7. Checked {traces} ordered pairs of twins.")
    msg(f"Worst deletion distances by length {worst}. Journal example 01220212 has distance 2.")

def numbers():
    assert 9**64<=2**16*8**63
    for t in range(1,10001):
        R=86016*t
        L=R-t-1
        assert 6*R+L<700000*t
        P=t-1
        K=(24*R+120+P-192*t-1)//24
        assert K+P<=L
    msg("Mask estimate and 10000 boundary calculations verified exactly.")

if __name__=="__main__":
    slots(); all_small(); numbers()
    msg("PASS. All finite checks succeeded.")
