"""Independent integer cross-check. No Lean declaration depends on its output."""
from itertools import permutations
from collections import Counter, defaultdict
from math import factorial

def pattern(p):
    return tuple(i+1 for i in range(1,len(p)-1) if p[i-1]<p[i]>p[i+1])
def split(n,S):
    return tuple(b-a for a,b in zip((0,)+S,S+(n+1,)))
def all_counts():
    # Key by the current peaks and the sign of the final step.
    # Vector coordinate i counts the words ending at rank i, from zero.
    layer={((),False):[1]}
    for n in range(1,23):
        counts=Counter()
        for (S,_),v in layer.items():
            counts[split(n,S)]+=sum(v)
        yield n,counts
        new=defaultdict(lambda:[0]*(n+1))
        for (S,rise),v in layer.items():
            up=new[S,True]
            down=new[S+(n,) if rise else S,False]
            below,above=0,sum(v)
            for i in range(n+1):
                up[i]+=below
                down[i]+=above
                if i<n:
                    below+=v[i]
                    above-=v[i]
        layer=new

def check():
    txt=[]
    a,b=0,1
    cases=checks=perms=0
    for n,counts in all_counts():
        assert len(counts)==b and min(counts.values())>0
        assert sum(counts.values())==factorial(n)
        if n<=9:
            direct=Counter(split(n,pattern(p)) for p in permutations(range(n)))
            assert counts==direct
            perms+=factorial(n)
        a,b=b,a+b
        best={}
        for D,c in counts.items():
            s=len(D)-1
            best[s]=max(c,best.get(s,0))
            cases+=1
            if max(D)-min(D)<2:
                continue
            for i,x in enumerate(D):
                for j,y in enumerate(D):
                    if x==min(D) and y==max(D):
                        e=list(D)
                        e[i]+=1
                        e[j]-=1
                        assert c<counts[tuple(e)],(D,e)
                        checks+=1
        assert all(max(D)-min(D)<=1 for D,c in counts.items() if c==best[len(D)-1])
        txt.append(f'n={n:2}  positive={len(counts):6}  total={sum(counts.values())}')
        if n==18:
            for D,c in sorted(counts.items()):
                if len(D)==5 and max(D)-min(D)==1:
                    txt.append(f'  {D}  {c}  best={c==best[4]}')
        if n==11:
            for D in [(2,4,6),(3,4,5),(4,4,4)]:
                txt.append(f'  {D}  {counts[D]}')
    txt.append(f"PASS. {perms} direct permutations, {cases} positive masks, {checks} extreme-pair transfers.")
    s="\n".join(txt)+"\n"
    print(s)

if __name__=="__main__":
    check()
