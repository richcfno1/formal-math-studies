"""Cross-check on literal strings. No project data, Lean output, or imported proof code."""
from collections import Counter
from itertools import product

flip=str.maketrans("01","10")

def morph(w):
    return "".join(c+c.translate(flip) for c in w)

def step(w):
    m=morph(morph(w))
    assert m[0]==m[-1]==w[0]==w[-1]
    return m[1:-1]

def kmp(w):
    table=[0]*len(w)
    for i in range(1,len(w)):
        j=table[i-1]
        while j and w[i]!=w[j]:j=table[j-1]
        table[i]=j+int(w[i]==w[j])
    j=table[-1]
    while j:
        yield len(w)-j
        j=table[j-1]

def literal(x):
    n=len(x)
    return any(x[i:i+2*d+1]==(y:=x[i:i+d])+y+y[0]
               for d in range(1,(n-1)//2+1) for i in range(n-2*d))

def weight(w):
    doubles=(w[0]==w[1])+(w[-1]==w[-2])
    if w[0]==w[-1]:return (1,64 if doubles else 192)
    return [(2,128),(4,112),(8,192)][doubles]

def cost(w,p):
    a,b=weight(w)
    return a*17*4**p+b

def local():
    ff=["".join(t) for t in product("01",repeat=5) if not literal("".join(t))]
    bills=[cost(l+r,sum(l[:j]==r[-j:] for j in range(1,6))) for l in ff for r in ff]
    assert max(bills)==12*96
    print("Free five-letter ends",len(ff),"pairs",len(bills),"max charge",max(bills))
    totals=Counter()
    for w in map("".join,product("01",repeat=6)):
        if literal(w[:3]) or literal(w[3:]):continue
        z,c=weight(w)
        for a,b in product([0,1],repeat=2):
            x=morph(w)[a:12-b]
            y,h=weight(x)
            g=sum(x[d:]==x[:-d] and d%2==1 for d in range(len(x)-4,len(x)))
            f=int(a+b==2 and w[0]==w[-1])
            if y*4**g<=z*4**f:totals["weaker"]+=1
            else:
                assert y*4**g==2*z*4**f
                assert h+96*(a+b)<=2*c
                if h+96*(a+b)==2*c:
                    totals["sharp"]+=1
                    if (y,h)==(1,64):assert (a,b,z,c)==(1,1,2,128)
                    if (y,h)==(2,128) and (a+b)%2==0:assert (a,b,z,c)==(0,0,1,64)
                else:totals["offset"]+=1
    print("Local steps",dict(totals))

def constructed():
    w="001001100100"
    print("p, length, periods by prefix function")
    shortest={}
    for p in range(3,12):
        periods=list(kmp(w))
        print(p,len(w),periods)
        assert len(periods)==p and 3*len(w)==34*4**(p-3)+2
        shortest[len(w)]=(w,p)
        if p!=11:w=step(w)
    return shortest

def audit(end):
    shortest=constructed()
    free=[""]
    nf=nn=nd=0
    first={}
    print("n, free, proper factors free, maximum p, largest charge")
    for n in range(1,end+1):
        nextlevel=[]
        near=[]
        for y in free:
            for c in "01":
                w=y+c
                # Only a suffix could be a new forbidden occurrence.
                if any(w[-2*d-1:-d]==w[-d-1:] for d in range(1,n//2)):continue
                near.append(w)
                if n<3 or n%2==0 or w[:n//2+1]!=w[n//2:]:nextlevel.append(w)
        free=nextlevel
        if n<=12:
            allwords=list(map("".join,product("01",repeat=n)))
            assert free==[w for w in allwords if not literal(w)]
            assert near==[w for w in allwords if not literal(w[:-1]) and not literal(w[1:])]
        nf+=len(free)
        nn+=len(near)
        maxima=0
        top=0
        att=[]
        for w in near:
            periods=[d for d in range(1,n) if w[d:]==w[:-d]]
            p=len(periods)
            maxima=max(maxima,p)
            first.setdefault(p,n)
            if n<6:
                assert p<=2
                continue
            bill=cost(w,p)
            top=max(top,bill)
            assert bill<=96*n
            if 17*4**p+64==96*n and p>=3:att.append(w)
            if n>=12 and periods and periods[0]<=n-6:
                nd+=1
                doubles={i%2 for i in range(n-1) if w[i]==w[i+1]}
                assert len(doubles)==1
                a=1-doubles.pop()
                b=(n+a)%2
                padded=w[0].translate(flip)*a+w+w[-1].translate(flip)*b
                v=padded[::2]
                assert morph(v)==padded
                pv=list(kmp(v))
                assert [d//2 for d in periods if d%2==0]==[d for d in pv if 2*d<n]
                assert all(n-d<=4 for d in periods if d%2)
                if n<=46:assert not literal(v[:-1]) and not literal(v[1:])
        if n in shortest:
            v,p=shortest[n]
            assert p==maxima and sorted(att)==sorted((v,v.translate(flip)))
            assert set(att)<=set(free)
        else:assert not att
        if n<=12 or n in shortest or n==end or n%25==0:
            print(n,len(free),len(near),maxima,top if n>=6 else "-")
    print("First lengths for counts in the enlarged class",first)
    print("Totals. Free",nf,"proper factors free",nn,"desubstitutions",nd)

if __name__=="__main__":
    if not __debug__: raise SystemExit("Run without optimization to enable assertions.")
    local()
    audit(182)
    print("PASS. Independent checks agree.")
