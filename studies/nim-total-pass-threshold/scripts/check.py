"""Small direct normal-play recursion. This file is never imported by Lean."""
from itertools import product, combinations_with_replacement
from functools import cache, reduce
from operator import xor
from math import comb

def solve(gate):
    @cache
    def loss(x, p):
        if p and gate(x) and loss(x, False):
            return False
        for i,a in enumerate(x):
            for t in range(a):
                y=x[:i]+(t,)+x[i+1:]
                if loss(tuple(sorted(y)), p):
                    return False
        return True
    return loss

def check_thresholds():
    states, failures = 0, 0
    for n in range(1,7):
        xs=list(combinations_with_replacement(range(14), n))
        assert len(xs)==comb(13+n,n)
        for m in range(1,13):
            for kind, f in (("sum",sum),("max",max)):
                def gate(x):
                    return f(x)>=m
                loss=solve(gate)
                bad=[]
                for x in xs:
                    t=reduce(xor,x)
                    for p in (False,True):
                        states+=1
                        if loss(x,p)!=(t==int(p and gate(x))):
                            assert p
                            bad.append(x)
                expect=((n==1 and m>1) or
                        (n==2 and m%4 in (0,3)) or
                        (n==3 and m%4==0)) if kind=="sum" else (
                        m>1 if n==1 else m%2==0)
                assert bool(bad)!=expect,(kind,n,m,bad[:1])
                failures+=bool(bad)
                loss.cache_clear()
    print("Both flags, total/maximum, 1..6 heaps each 0..13, cutoffs 1..12.")
    print(states,"state comparisons,",failures,"invalid parameter triples witnessed.")

def all_gates():
    # Two ordered heaps. Gates are false unless both heap sizes lie in 0..3.
    # The box is closed under xor with 1, and we include the sentinels b+2.
    box=list(product(range(4),repeat=2))
    cuts=0
    passes=0
    for bits in range(1<<15):
        g={(i,j) for k,(i,j) in enumerate(box[1:]) if bits>>k&1}
        paired=all(((a,a) in g)==((a^1,a) in g)==((a,a^1) in g)
                   for a in range(4))
        losses=set()
        ok=True
        for x,y in product(range(6),repeat=2):
            for p in (False,True):
                use = p and (x,y) in g
                win = ((use and (x,y,False) in losses) or
                       any((a,y,p) in losses for a in range(x)) or
                       any((x,b,p) in losses for b in range(y)))
                if not win:
                    losses.add((x,y,p))
                if win==((x^y)==int(use)):
                    ok=False
                cuts+=1
        assert ok==paired, bits
        passes+=ok
    print(1<<15,"ordered two-heap pass predicates;",passes,"paired;",cuts,"states.")
if __name__=="__main__":
    check_thresholds()
    all_gates()
    print("PASS. All finite checks agree with the formal theorems.")
