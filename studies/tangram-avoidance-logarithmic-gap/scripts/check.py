"""Independent finite tests of the decomposition, cuts, projection and budgets."""
from collections import Counter, defaultdict
from itertools import product
import random
out=[]
def report(s):
    print(s)
    out.append(s)
def parity(w,q):
    first={0:0}
    sig=0
    for j,c in enumerate(w[:1<<q],1):
        sig ^= (1<<int(c))
        if sig in first:
            u=w[first[sig]:j]
            assert u and u in w and all(n%2==0 for n in Counter(u).values())
            return u
        first[sig]=j
    raise ValueError("No parity collision")

def check_cut(u,b,q):
    k=len(u)//b
    full=[u[b*i:b*(i+1)] for i in range(k)]
    residual={}
    half=[]
    for j,x in enumerate(full):
        if x in residual:
            del residual[x]
            half.append(x)
        else:residual[x]=j
    leftovers=set(residual.values())
    assert len(leftovers)<=q**b
    pieces=[]
    for j,x in enumerate(full):
        pieces.extend(list(x) if j in leftovers else [x])
    pieces.extend(u[k*b:])
    singles=Counter(c for j in leftovers for c in full[j])+Counter(u[k*b:])
    assert all(n%2==0 for n in singles.values())
    for c,n in singles.items():half.extend(c for _ in range(n//2))
    assert half and pieces and all(pieces) and ''.join(pieces)==u
    assert Counter(pieces)==Counter(half+half)
    assert len(pieces)<=len(u)//b+(q**b+1)*b
    return len(pieces)-1

def check_project(pieces,l,r):
    assert sorted(pieces)==sorted(l+r)
    assert ''.join(l)==''.join(r)!=''
    for track in ['01','ab']:
        keep=lambda items: [v for x in items if (v:=''.join(c for c in x if c in track))]
        z,a,b=map(keep,(pieces,l,r))
        assert ''.join(a)==''.join(b)!=''
        assert sorted(z)==sorted(a+b) and len(z)<=len(pieces)
        assert len(''.join(z))*2==len(''.join(pieces))

def main():
    tot=0
    for q in (1,2,3):
        for w in product("012"[:q],repeat=(1<<q)):
            u=parity(''.join(w),q)
            for b in range(1,6):
                check_cut(u,b,q); tot+=1
    report(f"All length 2^q words, q=1..3, b=1..5. {tot} cuts checked.")
    rng=random.Random(1044)
    for _ in range(200):
        q=rng.randrange(2,9)
        w=''.join(str(rng.randrange(q)) for _ in range(rng.randrange(4,280)))
        u=list(w*2); rng.shuffle(u)
        for b in [1,2,3,4,7,17,67]:
            check_cut(''.join(u),b,q);tot+=1
    report("200 scrambled even-count words checked at seven block widths each.")
    for q in (8,10,12):
        def ruler(i):return chr(65+((i&-i).bit_length()-1) % q)
        w=''.join(ruler(i) for i in range(1,2**(q-1)+1))*2
        assert len(w)==1<<q
        for b in [2,3,5,11]:
            a=check_cut(w,b,q)
            assert a<len(w)
            tot+=1
    report("12 delayed parity repeats checked.")
    cnt=0
    for m in range(256,4097):
        h=m.bit_length()-1
        r=h-(h+2).bit_length()-2
        b=2**(r+1);q=m+r
        assert (h+2)*2**(r+2)<=m
        assert 2**q//b+(q**b+1)*b<=2**m
        cnt+=1
    report(f"{cnt} three-log boundary budgets checked, 256 <= m <= 4096.")
    for n in range(1,33):
        half=''.join(rng.choice("01")+rng.choice("ab") for _ in range(n))
        p1=list(half)
        p2=[half[:n],half[n:]]
        check_project(p1+p2,p1,p2)
    report("32 mixed witnesses with unequal left and right piece counts checked.")
    report(f"PASS. All finite checks succeeded. {tot} cuts, {cnt} budgets and 32 projections.")


if __name__=="__main__":main()
