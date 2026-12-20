from collections import defaultdict
from pathlib import Path
import sys,itertools
from binary import decode

def valid(w,l):
    L=len(w)
    for i in range(max(5,l+1),L+1):
        for p in range(4,4*i//5+1):
            d=(p+3)//4 if p>4 else 2
            if i>=d+p and w[i-d:i]==w[i-p-d:i-p]:return False
    return True

def grow(candidates):
    for b,w,st in candidates:
        for k in (0,1):
            ns=st[1:4]+(st[4],st[0]) if k else st[1:4]+(st[0],st[4])
            nw=w+(ns[3],)
            if valid(nw,len(w)):yield b+str(k),nw,ns

def comp():
    for p in itertools.permutations(range(5)):
        yield tuple(p[(p.index(i)+1)%4] if i!=p[4] else p[4] for i in range(5)), tuple(p[(p.index(i)+1)%5] for i in range(5))

def chk(q,z,o):
    blocks=(z,o)
    if any(b in (x+y)[1:-1] for b in blocks for x in blocks for y in blocks):return False
    for pair in ['01','10','11']:
        if not valid(decode(blocks[int(pair[0])]+blocks[int(pair[1])],5)[1],q+4):return False
    for pair in ['01','10','11']:
        exp=lambda w:''.join(blocks[int(x)]for x in w)
        w=decode(exp(exp(pair)),5)[1]
        for p in range(4,4*(4+2*q)):
            d=(p+3)//4 if p>4 else 2
            for i in range(q*q):
                if w[i:i+d]==w[i+p:i+p+d]:return False
    return True

def find(maxq):
    c=[('',(0,1,2,3),tuple(range(5)))]
    for q in range(1,maxq+1):
        c=list(grow(c))
        g=defaultdict(list)
        for b,w,s in c:g[s].append(b)
        N=sum(len(g[z])*len(g[o])for z,o in comp())
        if q%5==0 or N:print(q,len(c),len(set(s for _,_,s in c)),N,flush=True)
        if q<13:continue
        for z,o in comp():
            for x in g[z]:
                for y in g[o]:
                    if chk(q,x,y):
                        print('FOUND',q,x,y,flush=True); return
        if len(c)>200000:break
if __name__=='__main__': find(200)
