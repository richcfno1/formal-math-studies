"""Finite independent checks of Campbell's costs and the reduction and coding lemmas."""
from dataclasses import dataclass
from math import isqrt

@dataclass(frozen=True)
class Node:
    k: int
    tag: int
    sub: tuple = ()
    def shift(self, e):
        return Node(self.k+e, self.tag, self.sub)
    def encode(self):
        return ((1,)*(self.k//2)+(0,self.k%2,int(bool(self.sub)),self.tag)
                +sum((u.encode() for u in self.sub),()))
    def eval(self,b):
        if not self.sub:
            return b**self.k*(self.tag+1), self.k, 1
        (x,s,i),(y,t,j) = (v.eval(b) for v in self.sub)
        return b**self.k*(x+y if self.tag else x*y),self.k+s+t,1+i+j

def decode(digits):
    q = 0
    while next(digits) == 1:
        q += 1
    k = 2*q+next(digits)
    op, tag = next(digits),next(digits)
    return Node(k,tag,(decode(digits),decode(digits)) if op else ())

def reduce(b,n,split):
    def leaf(t):
        if t==b:
            return Node(1,0),0
        return Node(0,t-1),1
    if n<=b:
        return leaf(n)
    x,y,op = split[n]
    u,i = reduce(b,x,split)
    v,j = reduce(b,y,split)
    if op and x==y==2:
        op=0
    if op and x==1:
        return Node(0,1,(u,v)),j+1
    if op:
        return Node(0,1,(u,v)),i+j+1
    if i==0:
        return v.shift(u.k),j
    if j==0:
        return u.shift(v.k),i
    return Node(0,0,(u,v)),i+j

def check(b,N):
    d = 4 if b==2 else b*(b+5)
    assert b*5**d<=6**d
    assert all(b*x**d<=b**d for x in range(1,b))
    cost = [0]+[1]*b
    split = {}
    for n in range(b+1,N+1):
        opts = [(cost[x]+cost[n-x],x,n-x,1) for x in range(1,n//2+1)]
        opts.extend((cost[x]+cost[n//x],x,n//x,0)
                    for x in range(2,isqrt(n)+1) if n%x==0)
        c,x,y,op = min(opts)
        cost.append(c)
        split[n] = x,y,op
    digits,closed = [],0
    for n in range(1,N+1):
        t,r = reduce(b,n,split)
        value,mass,nodes = t.eval(b)
        assert n==value and mass<=cost[n] and nodes<=4*r+1
        assert b**r * n**d <= b**(d*cost[n])
        code = t.encode()
        assert 2*len(code)<=mass+8*nodes
        assert all(0<=i<b for i in code)
        stream = iter(code)
        assert decode(stream)==t and next(stream,None) is None
        digits.append(code)
        closed += int(n==b**cost[n])
    digits.sort()
    assert all(x!=y[:len(x)] for x,y in zip(digits,digits[1:]))
    print(f'b={b}: verified all n=1..{N}, {closed} exact growth-bound hits')
    if b==2:
        print('C2(1),...,C2(23) =',cost[1:24])
        assert cost[23]==7 and cost[47]==8

for b in (2,3,4,5,7,10):
    check(b,2048)
for r in (800,801,1024):
    for s in (2**r,2**r+1,3**r):
        m = r*s
        assert (r+1)*s+2**r-2 <= m+m//400
        assert 3*m//4<m
print('Exact exponent comparisons at sample large block parameters passed.')
print('No large counterexample was enumerated. Existence and sparsity are proved in Lean.')
