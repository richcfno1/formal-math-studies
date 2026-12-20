"""Cross-check the finite graph without the regular expression in graph.py."""
from pathlib import Path
from itertools import product
from graph import certificate, graph, states, forced

log=[]
def record(*args):
    msg=' '.join(map(str,args))
    print(msg,flush=True)
    log.append(msg)

def clean(s):
    for p in range(1,(len(s)+1)//2):
        for i in range(len(s)-2*p):
            if s[i:i+p+1]==s[i+p:i+2*p+1]:
                return False
    return True

def build(n):
    t=['']
    for _ in range(n):
        t=[w+b for w in t for b in '01' if clean(w+b)]
    return t

def block(w):
    x='0'+w
    return clean(x) and not any(clean(b+x[:11]) for b in '01')

def path(w):
    out=[w]
    while True:
        for j,b in product(range(len(w),-1,-1),'01'):
            y=w[:j]+b+w[j:]
            if clean(y):
                w=y
                out.append(y)
                break
        else:return out

origin=path('0')
record('Standard path:',', '.join(origin))
assert len(origin)==12 and origin[-1]=='001001100100'
for w in build(10):
    for b in '01':assert not clean(w[:5]+b+w[5:])
record('Middle test on',len(build(10)),'length-10 words, both letters verified.')
W=build(24)
assert W==states(24)
G={}
for w in W:
    assert forced(w)==block(w)
    G[w]=set()
    for j,b in product(range(5),'01'):
        y=w[:j]+b+w[j:]
        if j==0 and b=='1' and block(w):continue
        if clean(y):
            assert y[:24] in W
            G[w].add(y[:24])
assert G==graph()
record('Graph size',len(W),'edge count',sum(map(len,G.values())))
record('States with forced first letter',sum(block(w) for w in W))
sizes=[]
while G:
    sizes.append(len(G))
    H={w:v for w,v in G.items() if any(z in G for z in v)}
    assert len(H)<len(G)
    G=H
record('Surviving states after each simultaneous sink removal:',sizes+[0])
record('Maximum path length',len(sizes)-1)
assert len(sizes)==33
root=Path(__file__).resolve().parent
assert certificate()==(root.parent/'lean'/'Ranking.lean').read_text('utf8')
record('PASS. All finite checks succeeded, including regenerated rank source.')
