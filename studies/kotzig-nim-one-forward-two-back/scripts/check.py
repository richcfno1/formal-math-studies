"""Independent direct recursion on numbered vertices. No Lean imports."""
from functools import cache
from itertools import product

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

def starts():
    total=0
    print(" n     P     +1    -2       distinct states")
    for n in range(3,33):
        p,F,B,c=solve(n,1,n-2)
        assert p==(n%10 in (3,7,8))
        assert F==(n%10 in (2,6)) and B==(n%5 in (4,0,1))
        assert solve(n,2,n-1)==(p,B,F,c)
        assert solve(n,n-2,1)==(p,B,F,c)
        print(f"{n:2d} {int(p):5d} {int(F):5d} {int(B):5d} {c:20d}")
        total+=c
    print(total,"states over the forward boards. Mirrors and swapped steps rechecked.")

@cache
def direct(w):
    n=len(w)+1
    def child(d):
        b="0"+w
        return b[d+1:]+b[:d]
    return not any(direct(child(d)) for d in (1,n-2) if w[d-1]=="1")
def families():
    count=0
    for l in range(2,11):
        for z in product("01",repeat=l):
            w="".join(z)
            if w[1]!="0" or w[-1]!="0":
                continue
            x,t=w,0
            while x.endswith("10"):
                x,t=x[:-2],t+1
            for k in range(11):
                if x.endswith("00"):
                    assert direct(w+"1"*k)==(int(w[0])+t%2<=k%5<=2+t%2)
                elif not x:
                    assert direct(w+"1"*k)==(1<=k%5<=3 if t%2 else k%5==2)
                else:continue
                count+=1
    print(count,"binary-word instances from the two families checked.")
if __name__=="__main__":
    starts()
    families()
    print("PASS. All finite checks agree with the Lean proofs.")
