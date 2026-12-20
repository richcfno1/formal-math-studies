"""Independent direct recursion on numbered vertices. No Lean imports."""
from functools import cache
from math import gcd

def solve(n,a,b):
    @cache
    def p(i,seen):
        replies=[]
        for d in {a,b}:
            j=(i+d)%n
            if not seen>>j&1:
                replies.append(p(j,seen|1<<j))
        return not any(replies)
    def wins(d):
        j=d%n
        return bool(j) and p(j,1|1<<j)
    return p(0,1),wins(a),wins(b),p.cache_info().currsize


def predicted(a,b):
    g=gcd(a,b)
    A,B=a//g,b//g
    c=A+B
    return c%2==0 or A%2==(c+1)//2%2

def check():
    total,boards=0,0
    print(" a+b    pairs       distinct states     both win    unique win")
    for k in range(2,21):
        states=both=0
        for a in range(1,k):
            b=k-a
            p,F,B,count=solve(2*k,a,b)
            assert not p and F==predicted(a,b) and B==predicted(b,a)
            assert F and B or F!=B
            states+=count
            both+=int(F and B)
            boards+=1
        print(f"{k:4d} {k-1:8d} {states:21d} {both:12d} {k-1-both:13d}")
        total+=states
    print(boards,"ordered pairs,",total,"total states, counting each board separately.")
    for a,b in [(6,9),(6,15),(12,18),(20,20),(40,48)]:
        outcome=solve(2*(a+b),a,b)
        assert outcome[0] is False and outcome[1:3]==(predicted(a,b),predicted(b,a))
        print(f"Steps {a},{b} on {2*(a+b)} vertices. Wins {outcome[1]}, {outcome[2]}.")
    print("PASS. All finite checks agree with the Lean proofs.")
if __name__=="__main__":
    check()
