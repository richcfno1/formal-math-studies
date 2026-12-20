"""Rebuild the strategy from an exhaustive independent game search, then compare with lean/Strategy.lean."""
from pathlib import Path
from functools import cache
from itertools import product
import argparse

def moves(H):
    # Sorted tuples of positive heap heights. Enumerate one representative per pair of sizes.
    for i,a in enumerate(H):
        if i and H[i-1] == a:
            continue
        for b in range(a):
            yield (a,b),tuple(sorted(H[:i]+((b,) if b else ())+H[i+1:]))
        for j in range(i+1,len(H)):
            if j>i+1 and H[j-1]==H[j]:
                continue
            yield (a,H[j]),tuple(sorted(H[:i]+H[i+1:j]+H[j+1:]+(a+H[j],)))

@cache
def losing(H):
    results = [losing(y) for _,y in moves(H)]
    return not any(results)

def heaps(w):
    return tuple(i for i,b in enumerate(w,1) for _ in range(b))

def key(H):
    return sum(32**a for a in H)

def paired(H):
    return all(H.count(a)%2==0 for a in H)

@cache
def needed(x):
    # Heuristic: defer paired nodes during set minimization. Verify every node later.
    assert losing(x)
    if paired(x):
        return frozenset()
    rows = {x}
    for _,w in moves(x):
        best = min((needed(y) for _,y in moves(w) if losing(y)),
                   key=lambda child:len(child-rows))
        rows.update(best)
    return frozenset(rows)

def build(positions):
    R=set()
    for x in sorted(positions,key=lambda p:(sum(p),p)):
        if losing(x):
            R.update(needed(x))
            R.add(x)
        else:
            y=min((y for _,y in moves(x) if losing(y)),key=lambda y:len(needed(y)-R))
            R.update(needed(y))
            R.add(y)
    todo=sorted(R)
    while todo:
        x=todo.pop()
        for _,w in moves(x):
            y=next(y for _,y in moves(w) if y in R or paired(y))
            if y not in R:
                R.add(y)
                todo.append(y)
    assert all(losing(x) for x in R)
    return sorted(R,key=key)

def pack(rs):
    assert all(0<a<64 and 0<=b<64 for a,b in rs)
    return sum((a*64+b)*4096**i for i,(a,b) in enumerate(rs))

def name(x):
    return ",".join(map(str,x)) or "empty"

def move(m):
    a,b=m
    return f"{a}>{b}" if b<a else f"{a}+{b}"

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--show-table",action="store_true",help="print the human-readable strategy")
    show=parser.parse_args().show_table
    A=[(a,b,c,d) for d,c,b,a in product(range(8),range(10),range(15),range(29))
       if a+2*b+3*c+4*d<=28 and (a+c)%2==0 and any(x%2 for x in (a,b,c,d))]
    exceptions=[w for w in A if losing(heaps(w))]
    print("In scope:",len(A),"Losing:",exceptions)
    print("States in exhaustive recursion:",losing.cache_info().currsize)
    assert exceptions==[(3,3,5,1)]
    R=build([heaps(w) for w in A])
    idx={x:i for i,x in enumerate(R)}
    def answer(w):
        return next((m,y) for m,y in moves(w) if y in idx)
    top=max(max(x,default=0) for x in R)
    assert top<15 and all(len(x)<32 for x in R)
    print("Losing rows:",len(R),"Maximum heap in rows:",top)
    print("Initial row:",idx[heaps(exceptions[0])])
    docs=["# H lists heap sizes. a>b denotes a cut, a+b a merge. @ numbers index losing rows.",
          "# Row entries encode first move, reply, target. WIN lines encode one winning move."]
    nodes=[]
    count=0
    for i,x in enumerate(R):
        docs.append(f"@{i}  H={name(x)}")
        replies=[]
        for m,w in moves(x):
            r,y=answer(w)
            line=f"  {move(m)}  {move(r)}  @{idx[y]}"
            assert sum(y)+len(y)<sum(w)+len(w)<sum(x)+len(x)
            docs.append(line)
            replies.append(r)
            count+=1
            if x==heaps(exceptions[0]):
                print(line,"H="+name(y))
        nodes.append((key(x),pack(replies)))
    print("Responses:",count)
    wins=[]
    for w in A:
        if w in exceptions:
            continue
        r,y=answer(heaps(w))
        docs.append(f"WIN H={name(heaps(w))}  {move(r)}  @{idx[y]}")
        wins.append(r)
    print("Winning starts:",len(wins))
    if show:
        print(*docs,sep="\n")
    def tree(arr,prefix=""):
        if not arr:
            return ".leaf"
        i=len(arr)//2
        z,rs=arr[i]
        pad=prefix+"  "
        return ("(.node\n"+pad+tree(arr[:i],pad)+f" {z} {rs}\n"
                +pad+tree(arr[i+1:],pad)+")")
    lean="""import Certificate

namespace Amalgamation
noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def strategy : Tree :=
  """+tree(nodes,"  ")+"""

def wins : ℕ :=
  """+str(pack(wins))+"""

theorem checked : check strategy strategy = true := by decide +kernel
theorem starts : covered strategy others wins = true := by decide +kernel
theorem root : contains (key 3 3 5 1) strategy = true := by decide +kernel

end
end Amalgamation
"""
    path=Path(__file__).resolve().parent.parent/"lean"/"Strategy.lean"
    if path.read_text("utf-8")!=lean:
        raise ValueError("Mismatch in lean/Strategy.lean")
    print("PASS. All finite checks and regeneration complete.")

if __name__=="__main__":
    main()
