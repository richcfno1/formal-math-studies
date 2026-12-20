"""Independent finite tests for Conjecture 18. Standard library only."""
from itertools import product, combinations

def words(n):
    return map("".join, product("01", repeat=n))

def prefix(w,i):
    return w[:i].count("1")

def fits(w,x):
    return all(x[i:i+t].count("1")<=prefix(w,t)
               for t in range(1,min(len(w),len(x))+1)
               for i in range(len(x)-t+1))

def normal(w):
    return fits(w,w)

def good(w,t):
    return [x for x in words(t) if fits(w,x)]

def envelope(w,T):
    B=[0]
    for i in range(1,T+1):
        B.append(min(B[i-j]+prefix(w,j) for j in range(1,min(i,len(w))+1)))
    return B

def cross(w,x):
    return all(prefix(x,len(w)+i+j)<=prefix(w,len(w))+prefix(x,i)+prefix(x,j)
               for i in range(len(x)-len(w)+1)
               for j in range(len(x)-len(w)-i+1))

def test(w,T):
    B=envelope(w,len(w)+T)
    Q=[z-w.count("1") for z in B[len(w):]]
    for m in range(T+1):
        assert max(x.count("1") for x in good(w,m))==B[m]
        for x in words(m):
            caps=all(prefix(x,i)<=Q[i] for i in range(1,m+1))
            assert normal(w+x)==(caps and fits(w,x) and cross(w,x))
        for t in range(min(m,len(w))+1):
            if prefix(w,t)<=Q[m]:
                assert normal(w+"0"*(m-t)+w[:t][::-1])

def child(w):
    for c in ("0","1"):
        x=w+c
        if all(x[-i:].count("1")<=prefix(x,i) for i in range(1,len(x))):
            yield x

def main():
    seeds=[w for n in range(1,8) for w in words(n) if w.startswith("1") and normal(w)]
    lines=[]
    def log(*s):
        lines.append(" ".join(map(str,s)))
        print(lines[-1])
    log("Starting seeds through length 7",len(seeds))
    for w in seeds:
        test(w,7)
    log("Direct extension tests through length 7",len(seeds)*255)
    active={w:[w] for w in seeds}
    counts={w:[] for w in seeds}
    for m in range(1,20):
        active={w:[y for x in A for y in child(x)] for w,A in active.items()}
        for w,A in active.items():
            counts[w].append(len(A))
            if m<=7:
                assert set(A)=={w+x for x in words(m) if normal(w+x)}
        pairs=[(v,w) for v,w in combinations(active,2) if counts[v]==counts[w]]
        log("extension length",m,"unresolved pairs",len(pairs),pairs if len(pairs)<5 else "")
        if not pairs:
            break
        active={w:active[w] for w in sorted({x for p in pairs for x in p})}
    assert not pairs
    for w in ("1","110","111","11110","11111","1111110"):
        log(w,counts[w])
    log("PASS. All finite checks succeeded. The unrestricted proof is in Lean.")

if __name__=="__main__":
    main()
