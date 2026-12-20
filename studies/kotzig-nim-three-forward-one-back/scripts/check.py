"""Independent audit. Read the Moore table only; ignore all auxiliary certificates.
Use absolute vertices and true integer move lengths for direct minimax tests.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
import re

data=(Path(__file__).resolve().parents[1]/"lean"/"Tables.lean").read_text("utf-8")
number=int(re.search(r"def machine : Nat := (0x[0-9a-f]+)",data)[1],16)
row=[]
for _ in range(722):
    number,val=divmod(number,4194304)
    pair,r0=divmod(val,1024)
    out,r1=divmod(pair,1024)
    assert 0<=r0<722 and 0<=r1<722 and 0<=out<4
    row.append((r0,r1,out))
assert number==0
csv_path=Path(__file__).with_name("machine.csv")
assert csv_path.read_text().splitlines()[1:]==[f"{i},{a},{b},{g}" for i,(a,b,g) in enumerate(row)]

def read(s,q=0):
    for b in s:
        q=row[q][int(b)]
    return q

def nim(s):
    return row[read(s)][2]

def excluded(options):
    x=0
    while x in options:
        x+=1
    return x

def audit_local():
    # Rebuild the complete sets of triples by saturation from the origin.
    counts=[]
    checked=0
    for a,b,c in product('01',repeat=3):
        p=a+b+c
        root=(read(p),read('0'+p),0)
        seen={root}
        stack=[root]
        while stack:
            u,v,w=stack.pop()
            for d in '01':
                nxt=tuple(row[x][int(d)] for x in (u,v,w))
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
                value=row[nxt[0]][2]
                if value==3:
                    continue
                children=[]
                if c=='1':
                    children.append(row[read('0'+a+b,nxt[2])][2])
                if d=='1':
                    children.append(row[v][2])
                assert 3 not in children and excluded(children)==value
                checked+=1
        counts.append(len(seen))
    print("Independent synchronized closure",counts,"active transitions",checked)
    orbit=[0]
    while row[orbit[-1]][1] not in orbit:
        orbit.append(row[orbit[-1]][1])
    i=orbit.index(row[orbit[-1]][1])
    print("Unary walk tail",i,"period",len(orbit)-i)
    assert all((row[x][2]==0)==(m%4==2) for m,x in enumerate(orbit) if m>=4)
    assert i>=4 and (len(orbit)-i)%4==0

def absolute(n):
    @lru_cache(None)
    def evaluate(i,visited):
        children=[]
        for step in (3,n-1):
            j=(i+step)%n
            bit=1<<j
            if visited & bit:
                continue
            children.append(evaluate(j,visited|bit))
        value=excluded(children)
        word=[int(not visited&(1<<((i+d)%n))) for d in range(1,n)]
        assert nim(word)==value,(n,i,visited)
        return value
    g=evaluate(0,1)
    f=evaluate(3,1+(1<<3))
    b=evaluate(n-1,1+(1<<(n-1)))
    m=n-1
    expected=(1,0,0) if m%2 else (2,1,0) if m%4==0 else (0,2,2) if m==6 else (0,1,1)
    assert (g,f,b)==expected
    count=evaluate.cache_info().currsize
    print("n",n,"initial,forward,backward",g,f,b,"reachable",count)
    evaluate.cache_clear()
    return count

def other_boards(n):
    @lru_cache(None)
    def result(x,open_cells):
        kids={result(y,open_cells-{y}) for y in ((x+3)%n,(x-1)%n) if y in open_cells}
        return excluded(kids)
    count=0
    for w in product('01',repeat=n-1):
        s=''.join(w)
        ok=s.startswith('000') or '111' not in s.lstrip('0').lstrip('1')
        assert (nim(s)<3)==ok
        if ok:
            left=frozenset(j+1 for j,c in enumerate(w) if c=='1')
            assert nim(s)==result(0,left)
            count+=1
    result.cache_clear()
    return count

def joint():
    @lru_cache(None)
    def lose(p):
        for k,(n,x,marks) in enumerate(p):
            for y in ((x+3)%n,(x-1)%n):
                if marks>>y&1:
                    continue
                if lose(p[:k]+((n,y,marks|1<<y),)+p[k+1:]):
                    return False
        return True
    total=0
    for sizes in list(product(range(5,13),repeat=2))+list(product(range(5,9),repeat=3)):
        values=[nim('1'*(n-1)) for n in sizes]
        assert lose(tuple((n,0,1) for n in sizes))==all(values.count(e)%2==0 for e in (1,2))
        total+=1
    print("Disjoint sums",total)
    lose.cache_clear()

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    audit_local()
    print("Reachable positions",sum(absolute(n) for n in range(5,31)))
    print("Accepted masks with token at zero, n=5..14",sum(other_boards(n) for n in range(5,15)))
    joint()
    print("PASS. Independent checks agree.")
