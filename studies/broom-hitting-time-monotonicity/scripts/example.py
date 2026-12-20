"""Check exact values with rational Dirichlet systems, without using the proof formulas."""
from fractions import Fraction as Q
from itertools import combinations

def solve(rows):
    n=len(rows)
    for i in range(n):
        pivot=next(j for j in range(i,n) if rows[j][i])
        rows[i],rows[pivot]=rows[pivot],rows[i]
        p=rows[i][i]
        rows[i]=[x/p for x in rows[i]]
        for j in range(n):
            if j!=i and rows[j][i]:
                c=rows[j][i]
                rows[j]=[x-c*y for x,y in zip(rows[j],rows[i])]
    return [r[-1] for r in rows]

def hitting(n, edges):
    N=[set() for _ in range(n)]
    for i,j in edges:
        assert i!=j
        N[i].add(j)
        N[j].add(i)
    mat=[]
    for y in range(n):
        eqs=[]
        for x,A in enumerate(N):
            line=[Q(0)]*(n+1)
            if x==y:
                line[x]=Q(1)
            else:
                line[x]=line[n]=Q(len(A))
                for i in A:line[i]=Q(-1)
            eqs.append(line)
        mat.append(solve(eqs))
    return sum(max(mat[x][y],mat[y][x]) for x,y in combinations(range(n),2))

def broom(n,d):
    return hitting(n,[(x,x+1) for x in range(d-1)]+[(d-1,i) for i in range(d,n)])

def check_core(d,edges,b):
    for o in range(d):
        def v(w):
            return hitting(d+1+b,edges+[(o,d)]+[(w,d+1+j) for j in range(b)])
        assert v(d)-v(o)>=(d-1)*b

if __name__=="__main__":
    print("Each row lists HT(B_n,d) for 2 <= d <= n-1.")
    for n in range(4,15):
        values=[broom(n,d) for d in range(2,n)]
        assert all(z.denominator==1 for z in values)
        assert all(v-u>=(d-1)*(n-d-1) for d,(u,v) in enumerate(zip(values,values[1:]),2))
        print(n,*values)
    for d in range(3,7):
        for b in range(1,4):
            for edges in [[(x,(x+1)%d) for x in range(d)],list(combinations(range(d),2))]:
                check_core(d,edges,b)
    print("Passed all broom, cycle and clique checks.")
