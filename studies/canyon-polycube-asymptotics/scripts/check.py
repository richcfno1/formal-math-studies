"""Compare three exact counts. Layer subsets and cell growth use no asymptotic recurrences."""
from functools import cache
from itertools import product
from math import comb

@cache
def layers(i,j,v):
    # The next layer is any nonempty product of two subsets of the current layer.
    n=v-i*j
    if n<0:return 0
    if n==0:return 1
    return sum(comb(i,k)*comb(j,l)*layers(k,l,n)
               for k in range(1,min(i,n)+1)
               for l in range(1,min(j,n//k)+1))
def count(v):
    return sum(layers(i,j,v) for i in range(1,v+1) for j in range(1,v//i+1))

def next_level(shapes):
    out=set()
    for s in shapes:
        for a in s:
            for k in range(3):
                for d in [-1,1]:
                    x=list(a)
                    x[k]+=d
                    x=tuple(x)
                    if x in s:continue
                    p=s|{x}
                    o=min(p)
                    out.add(frozenset(tuple(c-r for c,r in zip(w,o)) for w in p))
    return out
def satisfies(P,cut):
    for a,b,c in P:
        if a>cut and (a-1,b,c) not in P:return False
        if any(x>a and (y,z)==(b,c) for x,y,z in P):continue
        if any(x>a and y==b for x,y,z in P) and any(x>a and z==c for x,y,z in P):
            return False
    return True
def rectangle(P):
    return min(b for _,b,_ in P)==min(c for _,_,c in P)==0 and (
        (1+max(b for _,b,_ in P))*(1+max(c for _,_,c in P))==sum(a==0 for a,_,_ in P))
def main():
    log=["v  polycubes  cut=0  cut=1  rectangular"]
    shapes={frozenset({(0,0,0)})}
    for v in range(1,8):
        if v>1:shapes=next_level(shapes)
        solid=[s for s in shapes if satisfies(s,0)]
        literal=sum(satisfies(s,1) for s in shapes)
        full=sum(rectangle(s) for s in solid)
        assert full==count(v) and full<=len(solid)<=literal
        log.append(f"{v:1}  {len(shapes):9}  {len(solid):5}  {literal:5}  {full:11}")
    # First eight terms in OEIS A239257, offset 1.
    assert [count(i) for i in range(1,9)]==[1,3,7,16,35,73,151,304]
    log.append("Layer recurrence, exact counts at selected volumes")
    for i in (9,16,25,30,33,60,100):
        log.append(f"{i:3}  {count(i)}")
    log.append("PASS. Directly generated all translation classes through volume 7.")
    data="\n".join(log)+"\n"
    print(data,end="")

if __name__=="__main__":main()
