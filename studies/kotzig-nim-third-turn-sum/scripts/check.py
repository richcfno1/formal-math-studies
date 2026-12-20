"""Direct game tree on actual labelled circles. No three-row coordinates."""
from functools import lru_cache
from math import gcd

def solve(a,b):
    n=3*(a+b)
    @lru_cache(maxsize=None)
    def wins(x,visited):
        for move in (a,b):
            y=(x+move)%n
            if visited>>y&1:
                continue
            if not wins(y,visited|(1<<y)):
                return True
        return False
    answers=tuple(not wins(m,1|(1<<m)) for m in (a,b))
    assert wins(0,1)==any(answers)
    states=wins.cache_info().currsize
    wins.cache_clear()
    return answers,states

def prediction(a,b):
    g=gcd(a,b)
    A,B=a//g,b//g
    if (A+B)%2==0:
        return True,True
    return (A-B)%3==1,(B-A)%3==1

def main():
    total=checked=original=0
    for s in range(2,16):
        row=[]
        for a in range(1,s):
            b=s-a
            observed,count=solve(a,b)
            assert observed==prediction(a,b),(a,b,observed)
            total+=count
            checked+=1
            row.append(''.join(str(int(x)) for x in observed))
            if a<b and (b-a)%3:
                original+=1
                assert any(observed)
        print("sum",s,"openings in order of first distance",*row)
    for a,b in [(1,4),(2,5),(1,2),(2,3),(1,7),(1,3),(3,6),(1,1)]:
        for k in (2,3,4,11,30):
            observed,count=solve(k*a,k*b)
            assert observed==prediction(k*a,k*b)==prediction(a,b)
            total+=count
            checked+=1
        print("scaling by 2,3,4,11,30 verified",a,b,prediction(a,b))
    print("direct evaluations",checked,"visited states",total)
    print("strictly ordered conjecture cases among step sums through 15",original)
    print("PASS. All finite checks agree with the classification.")

if __name__=="__main__":
    main()
