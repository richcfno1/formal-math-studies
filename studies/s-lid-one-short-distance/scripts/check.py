"""Directly extend legal subsets by testing every earlier selected index."""
from collections import Counter
from math import comb
def W(n,k):
    return sum(comb(n-j*k,j) for j in range(n//(k+1)+1))
def run(k):
    S=set(range(1,k+1))-{k-1}
    L=[((),0)]
    a=[0]
    count=0
    first=None
    for m in range(1,111):
        hits=Counter(v for _,v in L)
        x=1
        while hits[x]:
            x+=1
        if x>8000:
            break
        if first is None:
            first=next(((v,[t for t,y in L if y==v]) for v in sorted(hits) if hits[v]>1),None)
        a.append(x)
        n=m-1
        assert x==W(n+k,k)+(W(n-k,k) if n>=k else 0)
        if n>k:
            assert x==a[n]+a[n-k]
        items=[(v,t) for t,v in L if all(j-i>k or (i,j)==(1,k) for j in t for i in t if i<j)]
        norm=dict(items)
        assert len(norm)==len(items)
        assert set(norm)==set(range(x))
        for v in range(x):
            y=v
            T=[]
            for j in range(n,0,-1):
                if a[j]<=y:
                    y-=a[j]
                    T.append(j)
            assert y==0 and tuple(reversed(T))==norm[v]
            count+=1
        L+=[(t+(m,),v+x) for t,v in L if all(m-i not in S for i in t)]
    return len(a)-1,a[-1],count,first
lines=["k terms last greedy_checks first_collision"]
total=steps=0
for k in range(2,33):
    n,x,c,f=run(k)
    lines.append(f"{k} {n} {x} {c} {f}")
    total+=c
    steps+=n
lines.append(f"PASS terms={steps} greedy={total}")
print(lines[1],lines[-1])
