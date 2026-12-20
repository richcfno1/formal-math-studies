"""Independent finite checks. Uses factorials and explicit sets of prefix outcomes."""
from math import factorial,prod
from itertools import product,combinations,accumulate

def digs(n,b):
    while n:
        n,x=divmod(n,b)
        yield x
def allowed(n,b,p):
    return all(x<p for x in digs(n,b))
def recode(n,b,t):
    return sum(x*t**j for j,x in enumerate(digs(n,b)))
def alive(k,b,p):
    a=[recode(x,b,p) for x in k]
    return factorial(sum(a))//prod(map(factorial,a))%p!=0
def tests(k,b,p):
    return all(allowed(sum(u),b,p) for d in range(1,len(k)+1) for u in combinations(k,d))
log=[]
def note(*x):
    line=' '.join(map(str,x))
    print(line,flush=True)
    log.append(line)

for p in [2,3,5]:
    totals=0
    for b in range(p,2*p+4):
        choices=[i+b*j for i in range(p) for j in range(p)]
        fail=0
        for k in product(choices,repeat=3):
            h=alive(k,b,p)
            ok=tests(k,b,p)
            assert not h or ok
            fail+=int(ok!=h)
            totals+=1
        assert (fail==0)==(b>=2*p-1)
    note("p",p,"two columns, triples checked",totals)

c=0
for p in [2,3,5]:
    for b in range(p,2*p+4):
        d=(b-1)//(p-1)-1
        for n in range(1,8):
            # One-digit obstructions suffice for necessity. Compute all
            # subsets of positions that miss at least one obstruction.
            bad=set()
            for k in product(range(p),repeat=n):
                if sum(k)<p:continue
                bad.add(sum(1<<j for j,z in enumerate(accumulate(k)) if allowed(z,b,p)))
            for q in range(1<<n):
                actual=not any(q&y==q for y in bad)
                points=[1]+[j+1 for j in range(n) if q>>j&1 and j]
                pred=points[-1]==n and all(y-x<=d for x,y in zip(points,points[1:]))
                assert actual==pred,(p,b,n,q)
                c+=1
note("Prefix schedules checked against all one-column tuples",c)

for b in range(2,11):
    a=(b,b)
    h=(b*b,1)
    assert not alive(a,b,2) and alive(h,b,2)
    assert a[0]+b*a[1]==h[0]+b*h[1]
    assert all(recode(x,b,1)==1 for x in a+h)
    assert all(allowed(x,b,2) for x in a+h)
note("Collected-term collisions verified for bases 2..10")
k3=[k for k in product([0,1,3,4,9,10,12,13],repeat=5)
    if sum(i*x for i,x in enumerate(k,1))==15]
s3=sorted(k for k in k3 if alive(k,3,2))
assert len(k3)==25 and len(s3)==4
note("Journal Example 23",len(k3),"tuples",s3)
note("PASS")
