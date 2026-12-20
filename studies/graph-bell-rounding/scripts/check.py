"""Independent integer checks. No Lean files, tables or output are parsed."""
from fractions import Fraction as Q
out=[]
def note(*v):
    line=" ".join(map(str,v))
    print(line)
    out.append(line)

# Restricted-growth words. Place vertices into any existing block
# compatible with all members, or open precisely one new block at the end.
def partitions(n,k):
    counts=[0]*(n+1)
    def visit(j,blocks):
        counts[j]+=1
        if j==n:
            return
        for c,b in enumerate(blocks):
            if all(abs(i-j)<=k for i in b):
                visit(j+1,blocks[:c]+[b+[j]]+blocks[c+1:])
        visit(j+1,blocks+[[j]])
    visit(0,[])
    return counts
def dynamic(n,k):
    states={0:1}
    values=[]
    for j in range(n+1):
        values.append(sum(states.values()))
        nxt={}
        for mask,w in states.items():
            for new,mult in ((0,mask.bit_count()),(1,1)):
                key=(2*mask+new)%(1<<k)
                nxt[key]=nxt.get(key,0)+w*mult
        states=nxt
    return values

for k in range(6):
    a=partitions(11,k)
    assert dynamic(11,k)==a
    note("k =",k,"counts n = 0..11",a)

a=dynamic(200,3)
d=[1,-1,-2,-1,-5,-5,0,3,1]
for n in range(len(a)):
    assert sum(x*y for x,y in zip(d,a[n::-1]))==(int(n==0)-int(n==2))
note("Reciprocal coefficient identity through n = 200")
for x,sg in [(-2,1),(-Q(119,100),-1),(2,-1),(3,1)]:
    y=sum(c*x**(8-j) for j,c in enumerate(d))
    assert sg*y>0
    note("P(",x,") =",y)
bound=0
s=0
for c in d[:8]:
    bound=3*bound+abs(c)
    s+=bound
assert s==5490 and Q(119,100)**47>3050
idx=range(6,49,7)
for i in idx:
    l,m,r=[2*x for x in a[i:i+3]]
    gap=max((m-1)**2-(l+1)*(r+1),(l-1)*(r-1)-(m+1)**2)
    assert min(l,m,r)>=2 and gap>0
    note("i =",i,"a(i) =",a[i],"disjoint interval gap x4 =",gap)
assert all(any(n<=i<=n+6 for i in idx) for n in range(49))
note("PASS")
