"""Independent finite checks, with no external libraries."""
from itertools import combinations

def loss(n, k, p):
    return (n*n-8*(p*(n-p)-k))**2 + 16*n*k*(n-2)

def optimum(n, k):
    value,p=min((loss(n,k,p),p) for p in range(k+1,n//2+1))
    assert (n**4-value)%16==0
    return p,(n**4-value)//16

def value(deg):
    return sum((a-b)**2 for a,b in combinations(deg,2))

def enumerate_small(n):
    # Generate all labelled triangle-free graphs by extending their edge sets.
    edges=list(combinations(range(n),2))
    adj=[set() for _ in range(n)]
    best,second=-1,-1
    count,win=0,0

    def visit(start,m):
        nonlocal best,second,count,win
        if m>=n-1 and all(adj):
            queue=[0]
            seen={0}
            for x in queue:
                for y in adj[x]-seen:
                    queue.append(y)
                    seen.add(y)
            if len(seen)==n:
                count+=1
                deg=list(map(len,adj))
                sigma=value(deg)
                A=adj[0]
                B=set(range(n))-A
                complete=all(adj[x]==B for x in A) and all(adj[y]==A for y in B)
                if not complete:
                    second=max(second,sigma)
                if sigma>best:
                    best,win=sigma,0
                if sigma==best:
                    win+=1
        for j in range(start,len(edges)):
            x,y=edges[j]
            if adj[x].isdisjoint(adj[y]):
                adj[x].add(y)
                adj[y].add(x)
                visit(j+1,m+1)
                adj[x].remove(y)
                adj[y].remove(x)

    visit(0,0)
    assert second<best==optimum(n,0)[1]
    return count,best,win,second

if __name__=="__main__":
    print("n, connected triangle-free labelled graphs, best, winners, noncomplete optimum")
    for n in range(2,8):
        print(n,*enumerate_small(n))
    print("n, p0, sigma0, p1, sigma1")
    for n in [10,11,12,14,16,20,25,30,50,100]:
        for k in (0,1):
            p,v=optimum(n,k)
            deg=[n-p]*p+[p]*(n-p)
            deg[0]-=k
            deg[-1]-=k
            assert value(deg)==v
        print(n,*optimum(n,0),*optimum(n,1))
    for n in range(10,2001):
        assert loss(n,1,optimum(n,1)[0])<min(n*n*(2*n-1),32*n*(n-3))
    print("Checks passed.")
