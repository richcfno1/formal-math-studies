"""Direct finite checks of directives, prefix normalization and coverage.
Uses literal strings. The Lean proof does not read this script or its output.
"""
from itertools import product
from functools import lru_cache

flip=str.maketrans("01","10")
def bar(w):
    return w.translate(flip)
def rev(w,e):
    return (bar(w) if e else w)[::-1]

@lru_cache(maxsize=12000)
def close(w,d,e):
    # Try lengths in increasing order. The new letters, if any, are forced.
    b=w+str(d)
    for j in range(len(b)+1):
        candidate=b+rev(b[:j],e)
        if candidate==rev(candidate,e):
            return candidate
    raise AssertionError("missing closure")

def long_close(w,d,e):
    # A second implementation via longest suffix matching the reversed image.
    b=w+str(d)
    x=rev(b,e)+"#"+b
    pi=[0]*len(x)
    for k in range(1,len(x)):
        j=pi[k-1]
        while j and x[j]!=x[k]:j=pi[j-1]
        pi[k]=j+(x[j]==x[k])
    return b+rev(b[:len(b)-pi[-1]],e)

def factors(w,n):
    return {w[i:i+n] for i in range(len(w)+1-n)}

def slot(w,m,prefixes):
    r={(0,0):1,(0,1):1,(1,0):0,(1,1):0}
    for j,e in prefixes:
        if j>=m:break
        r[e,int(w[j])^e]=j+2
    return r

def right(w,e,f,r):
    s=str(f)
    if r==0:s+=str(f^1)
    v=w[max(0,r-1):]
    s+=bar(v) if e else v
    return s

def audit(w):
    prefixes=[(j,e) for j in range(len(w)+1) for e in (0,1) if w[:j]==rev(w[:j],e)]
    assert prefixes[:2]==[(0,0),(0,1)]
    H=[1,1]
    steps=0
    checked=0
    for (m,e),(p,t) in zip(prefixes[2:],prefixes[3:]):
        f=int(w[m])^e
        r=slot(w,m,prefixes)
        s=slot(w,p,prefixes)
        assert close(w[:m],w[m],t)==w[:p]
        assert 2*m+2-p==r[t,f]
        assert s=={**r,(e,f):m+2}
        assert sum(r.values())+sum(H)>=m+6
        assert all(r[x,y]+H[y]<=m+2 for x,y in r)
        steps+=1
        for n in range(m+1,p+1):
            if n>16 and n not in (p,m+1):continue
            checked+=1
            C={k:n+1-v for k,v in s.items()}
            if e==t:
                C[e,f]=p-m
                h=H
            else:
                h=[1,1]
                h[f]=n-1-m
            assert sum(C.values())-sum(h)<3*n
            tails={k:right(w,*k,v) for k,v in s.items()}
            for y in (0,1):
                assert h[y]<=min(C[0,y],C[1,y])
                assert tails[0,y][:h[y]]==tails[1,y][:h[y]]
            cover=set()
            for (x,y),size in C.items():
                for k in range(h[y]*x+1,size+1):
                    candidate=(w[:n][::-1]+tails[x,y][:k])[-n:]
                    cover.update([candidate,bar(candidate)])
            literal=factors(w,n)
            assert literal<=cover
            assert len(cover)<=6*n-2
        if e!=t:
            H=[1,1]
            H[f]=p-m
    return steps,checked

def sweep():
    done=set()
    maxlen=0
    skips=0
    length_checks=steps=0
    for pairs in product(range(4),repeat=6):
        w=""
        for a in pairs:
            d,e=divmod(a,2)
            v=close(w,d,e)
            assert v==long_close(w,d,e)
            skips+=any(v[:i]==rev(v[:i],t) for i in range(len(w)+1,len(v)) for t in (0,1))
            w=v
        if w in done:continue
        done.add(w)
        maxlen=max(maxlen,len(w))
        a,b=audit(w)
        steps+=a
        length_checks+=b
    print("Directive pairs of length six",4**6,"distinct outputs",len(done),"max length",maxlen)
    print("Steps skipping a prefix, counted with multiplicity",skips)
    print("Adjacent prefix pairs",steps,"word-length coverage tests",length_checks)

def close_to_bound():
    print("r, base length, final prefix length, distinct factors, difference from 6n")
    for r in range(1,7):
        w=""
        for d in "00"+"10"*r:w=long_close(w,d,0)
        n=len(w)
        for d,e in zip("01110",[0,0,1,1,0]):
            w=long_close(w,d,e)
        z=len(factors(w,n))
        assert z==6*n-10
        print(r,n,len(w),z,6*n-z)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Run with assertions enabled.")
    sweep()
    close_to_bound()
    print("PASS. Independent checks agree.")
