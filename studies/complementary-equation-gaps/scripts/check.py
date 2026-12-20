"""Independent greedy construction and finite tests. Uses standard Python only."""
from collections import Counter

def generate(N):
    A=[]
    blocked=set()
    B=[]
    x=1
    for j in range(4*N+1):
        while x in blocked:
            x+=1
        B.append(x)
        if j % 4 == 0:
            value=B[j//2]+B[j]+1
            assert value>x and (not A or value>A[-1])
            A.append(value)
            blocked.add(value)
        x+=1
    assert len(B)+sum(a<=B[-1] for a in A)==B[-1]
    assert blocked.isdisjoint(B)
    return A,B

def bits(N):
    u=[]
    for n in range(N+1):
        h,j=divmod(n,3)
        u.append(0 if j==0 else 1-u[h if j==1 else 2*h+1])
    return u

if __name__=="__main__":
    N=200000
    A,B=generate(N)
    u=bits(N)
    assert A==[7*n+3+v for n,v in enumerate(u)]
    r=[n for n,v in enumerate(u) if v]
    gaps=[b-a for a,b in zip(r,r[1:])]
    ag=[b-a for a,b in zip(A,A[1:])]
    assert set(gaps)=={1,2,3,4,5} and set(ag)=={6,7,8}
    first=[(d,r[gaps.index(d)],r[gaps.index(d)+1]) for d in range(1,6)]
    print("Greedy indices 0 through",N)
    print("A",A[:20])
    print("B",B[:20])
    print("r",r[:36])
    print("First occurrence (gap, left, right)",first)
    print("A gaps",sorted(Counter(ag).items()))
    print("r gaps",sorted(Counter(gaps).items()))
    for a in (1,2,4,5,7,23,47):
        for b in range(7):
            total=0
            for n,v in enumerate(u[b::a],1):
                total+=v
                assert abs(5*total-2*n)**3<=6561*n*n
    print("PASS discrepancy tests for 49 arithmetic progressions")
