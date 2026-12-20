"""Direct check on labelled permutations. No tree generation or polynomial recurrences."""
from itertools import permutations
from math import comb
from collections import Counter

def cat(k):
    return comb(2*k,k)//(k+1)

def avoid(w):
    # grow the set of possible first entries before each middle entry
    for j in range(1,len(w)-1):
        left=min(w[:j])
        if any(left<z<w[j] for z in w[j+1:]):
            return False
    return True

def score(w,r,l):
    n=0
    for i,x in enumerate(w):
        if sum(y>x for y in w[i+1:]) < r: continue
        if sum(y>x for y in w[:i]) < l: continue
        if any(y<x for y in w[:i]): n+=1
    return n

def main():
    rows=[]
    total=accepted=pairs=general=boundary=short=0
    for n in range(10):
        words=[]
        for w in permutations(range(n)):
            total+=1
            if avoid(w):
                words.append(w)
        assert len(words)==cat(n)
        accepted+=len(words)
        for l in range(n+2):
            p=Counter(score(w,1,l) for w in words)
            assert p==Counter(score(w,0,l+1) for w in words)
            pairs+=1
            if n<=l+2:
                assert p=={0:cat(n)}
                short+=1
            else:
                d=n-l-2
                assert max(p)==d and p[d]==cat(l+1)
                if d==1:
                    expected=cat(n)-cat(l+1)
                    boundary+=1
                else:
                    expected=cat(l+1)*comb(n-l-1,2)+2*(cat(l+2)-cat(l+1))
                    general+=1
                assert p[d-1]==expected>0
                rows.append(f"n={n}  l={l}  d={d}  top={p[d]}  next={expected}  coefficients="+str([p[j] for j in range(d+1)]))
    rows.append(f"PASS: {total} permutations, {accepted} avoiders, {pairs} whole-polynomial identities, {general} general cases, {boundary} linear cases and {short} constant cases.")

    print(rows[-1])

if __name__=="__main__":
    main()
