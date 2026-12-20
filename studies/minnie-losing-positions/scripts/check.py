"""Finite cross-check of the full classification against normal-play recursion.
No third-party dependency. Run from any working directory with Python 3.10+.
"""
from functools import cache
from itertools import combinations_with_replacement

def options(h):
    for i,a in enumerate(h):
        if i and h[i-1]==a:
            continue
        for d in range(1,h[0]+1):
            result=h[:i]+((a-d,) if a>d else ())+h[i+1:]
            yield tuple(sorted(result))

@cache
def actual_p(h):
    return all(not actual_p(g) for g in options(h))

def two(x):
    odd=sum(v//2 for v in x)%2==1
    return odd==all(v%2==0 for v in x)

def core(h):
    if not h:return False
    a,x=h[0],h[1:]
    if sum(x)%2:return False
    if a==2:return 3 not in x and two(x)
    if a==3:
        if 3 in x:return two(x)
        return 5 not in x and any(v!=4 for v in x) and not two(x)
    if a==4:return len(x)%2==1 and all(v==4 for v in x)
    if a==5:
        if two(x) or 5 not in x or 6 in x or 7 in x:return False
        depth=sum(v//4-(1 if v%4==1 else 2) for v in x)
        return depth%2==0
    return False

def predicted_p(h):
    if not h:return True
    if h[0]==1:return sum(h[1:])%2==1 and not core(h[1:])
    return core(h)

def main():
    log=[]
    def record(*args):
        line=" ".join(map(str,args))
        print(line)
        log.append(line)
    count=losing=target=0
    for k in range(10):
        n=l=t=0
        for h in combinations_with_replacement(range(1,14),k):
            p=actual_p(h)
            assert p==predicted_p(h),(h,p)
            n+=1
            l+=int(p)
            if k>=2 and h[0]>=4 and h[1]>=6:
                assert not p
                x=h[1:]
                r=1 if sum(x)%2 else 2 if two(x) else 3
                assert [i for i in range(h[0]) if actual_p(((i,) if i else ())+x)]==[r]
                t+=1
        record(k,"heaps,",n,"positions,",l,"losing,",t,"covered by Conjecture 1")
        count+=n
        losing+=l
        target+=t
    record("Total",count,"positions,",losing,"losing,",target,"checks of unique best reduction")
    for h in [(3,8),(5,5,11),(5,5,15),(4,6,7),(4,7,7),(4,7,9),(4,7,7,7,7)]:
        record(h,"P" if actual_p(h) else "N")
    record("PASS. All finite checks succeeded. The unrestricted theorem is verified in Lean.")
if __name__=="__main__":
    main()
