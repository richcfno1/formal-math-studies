"""Finite checks by reading the original u and v labels at ordinary tree addresses."""
from itertools import product

def grow(node):
    # (node type, its label, parent label)
    kind,y,x=node
    if kind=='v':
        return [('u',x+y,y)]
    return [('u',x+y-1,y),('v',x+y,y)]

def seed(p):
    # b-a is the virtual parent of the root. Its two actual children get b-1,b.
    a,b=p
    return ('u',a,b-a)

def read(q,w):
    state=seed(q)
    for step in w:
        children=grow(state)
        if int(step)>=len(children):
            return None
        state=children[int(step)]
    return state

def shape(node,depth):
    t,y,x=node
    return (t,y,tuple(shape(c,depth-1) for c in grow(node)) if depth else ())

def verify_sub(p,q,w):
    node=read(q,w)
    assert node[0]=='u'
    assert shape(node,9)==shape(seed(p),9)

def l(p):
    a,b=p
    return b-a,a+1
def r(p):
    a,b=p
    return 2*a-b,b-a
def up(p,s):
    for t in s:
        p=(l if t=='0' else r)(p)
    return p

def check():
    pivot=(0,1)
    A,B=(-1,2),(-3,5)
    rows=['  n            a            b    address of A    address of B']
    assert up(pivot,'010')==A
    for n in range(12):
        c=up(B,'0'*(2*n+1)+'1')
        assert c==up(A,'1'*(n+2)+'0')
        if n<2: assert c==[(18,-10),(47,-28)][n]
        a,b='0'+'10'*(n+2),'10'+'0'*(2*n+1)
        verify_sub(A,c,a)
        verify_sub(B,c,b)
        if n<6: rows.append(f"{n:3}{c[0]:13}{c[1]:13}    {a:16}{b}")
    words={up(pivot,s):s for n in range(13) for s in product('01',repeat=n)}
    assert len(words)==8191
    for p,s in words.items():
        node=read(p,''.join('0' if t=='0' else '10' for t in s[::-1]))
        assert node==seed(pivot)
        if s: assert (p[0]+p[1]*((1+5**0.5)/2)<(1+5**0.5)/2)==(s[-1]=='1')
    # Every allowed address through depth eleven in each of 625 trees.
    count=0
    for a,b in product(range(-12,13),repeat=2):
        level=[(seed((a,b)),'')]
        for _ in range(12):
            nxt=[]
            for node,w in level:
                t,y,x=node
                if t=='u':
                    count+=1
                    p=(y,x+y)
                    q=(a,b)
                    for d in reversed(w.replace('10','1')):
                        p=(l if d=='0' else r)(p)
                    assert p==q
                nxt.extend((v,w+str(i)) for i,v in enumerate(grow(node)))
            level=nxt
    rows.extend([f'{count} u-node addresses in 625 trees.','8191 binary codes through length 12.',
        'Both literal subtree matches through depth 9 for each of the first 12 candidates.','PASS'])
    return '\n'.join(rows)+'\n'

if __name__=='__main__':
    assert __debug__
    log=check()

    print(log,end='')
