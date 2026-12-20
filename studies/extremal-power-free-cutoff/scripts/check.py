"""Independent finite checks of the counting theorem, using only Python 3."""
from itertools import product
from fractions import Fraction
import random

def violation(w,b,plus):
    # Look for the shortest forbidden length at each candidate period p.
    # Trying periods in increasing order guarantees least period.
    for p in range(1,len(w)//12+1):
        x=b*p
        size=int(x)+int(plus or x!=int(x))
        if size>len(w): break
        for l in range(len(w)-size+1):
            if w[l:l+size-p]==w[l+p:l+size]:
                return l,l+size,p
    return None

def anchor_set(obs,g,k):
    l,r,p=obs
    b=1<<(p.bit_length()-1)
    low=l+p+2*b
    x=low+(b-low)%(4*b)
    marks=[]
    for i in range(k):
        first=x+4*b*i
        second=first+2*b
        assert second+p+2*b<r
        a=first if g>=first else second
        assert 0<a<r and a%(4*b) in [b,3*b]
        marks.append(a)
    assert len(set(marks))==k
    return marks

def test(w,n,b,plus,k):
    assert violation(w,b,plus) is None and 4*k+8<=b
    seen=set()
    owners={}
    failed=set()
    for g in range(len(w)+1):
        for a in "012"[:n]:
            z=w[:g]+a+w[g:]
            seen.add(z)
            obs=violation(z,b,plus)
            if obs:
                failed.add(z)
                for x in anchor_set(obs,g,k):
                    assert 1<=x<=len(w)
                    assert owners.setdefault(x,z)==z
    assert len(seen)==(len(w)+1)*n-len(w)
    assert k*len(failed)<=len(owners)<=len(w)
    return len(seen),len(failed),len(owners)

if __name__=="__main__":
    rng=random.Random(770)
    rows=[]
    def batch(label,words):
        num=total=failed=marked=0
        for args in words:
            a,b,c=test(*args)
            num+=1;total+=a;failed+=b;marked+=c
        row=f"{label}: {num} inputs, {total} distinct extensions by input, {failed} failures, {marked} marked positions"
        print(row,flush=True)
        assert failed>0
        rows.append(row)
    batch("binary up to length 11, ordinary 12",
          (("".join(x),2,Fraction(12),False,1) for i in range(12) for x in product("01",repeat=i)))
    def stressed():
        for b,plus,k in [(Fraction(12),False,1),(Fraction(25,2),False,1),(Fraction(16),True,2),(Fraction(81,4),True,3)]:
            for p in [1,2,3,4,5,7,8]:
                root="0"*(p-1)+"1"
                size=int(b*p)+int(plus or b*p!=int(b*p))
                z=(root*(size//p+1))[:size]
                for i in [0,1,size//2,size-2,size-1]:
                    for n in [2,3]:
                        w=z[:i]+z[i+1:]
                        yield w,n,b,plus,k
                        x="".join(rng.choices("012"[:n],k=9))
                        y="".join(rng.choices("012"[:n],k=7))
                        if violation(x+w+y,b,plus) is None:
                            yield x+w+y,n,b,plus,k
    batch("periodic tests with deleted letters",stressed())
    print("PASS. All finite checks completed.")
