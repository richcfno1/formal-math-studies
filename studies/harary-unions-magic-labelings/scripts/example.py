"""Generate both kinds of vertex-magic total labelings of t copies of K4."""
from argparse import ArgumentParser
from math import factorial
from itertools import permutations

EDGES = [(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]
X = [[0,1,4,7,11,9],[2,3,5,8,6,10]]
Z = [[6,0,16,13,9,11],[3,1,15,14,5,8],[4,2,17,12,7,10]]
LONG = [0,1,2,4,7,9,10,11,13,13,15,16]
FIXED = [1,2,3,3,4,4,4,5,5,6,7,8,8,10,10,11,12,12]

def ranks(t,p=None):
    """Return the six zero-based edge ranks per copy, in EDGES order."""
    if t<2:
        raise ValueError("At least two copies are required.")
    r=3 if t%2 else 0
    q=(t-r)//2
    ans=[]
    for k,row in enumerate(X):
        for j in range(q):
            u=j if p is None else p[k][j]
            vals=[u,u,j,j,q-1-u,q-1-u]
            ans.append([x*q+(LONG[x] if r else 0)+v for x,v in zip(row,vals)])
    if r:
        for row in Z:
            ans.append([FIXED[x]*q+x for x in row])
    return ans


def vertex_labels(labels,total):
    v=[total]*4
    for z,(i,j) in zip(labels,EDGES):
        v[i]-=z
        v[j]-=z
    return v


def make(t,vertex_first=False):
    c=(23 if vertex_first else 17)*t+2
    def copy(row):
        edge=[x+1+(4*t if vertex_first else 0) for x in row]
        return vertex_labels(edge,c),edge
    ans=list(map(copy,ranks(t)))
    labels=sorted(n for pair in ans for row in pair for n in row)
    assert labels==list(range(1,10*t+1))
    for v,e in ans:
        for i,x in enumerate(v):
            assert x+sum(z for z,b in zip(e,EDGES) if i in b)==c
    assert sorted(n for pair in ans for n in pair[int(not vertex_first)])==list(range(1,(4 if vertex_first else 6)*t+1))
    return ans


def lift(t,k):
    """Return lists of vertex, rim and opposite-edge labels for t H(3,4k)."""
    if k<1 or k%2==0:
        raise ValueError("The degree of the cover must be positive and odd.")
    n=4*k
    out=[]
    for row in ranks(t):
        rim=[row[[0,5,1,4][j%4]]*k+j//2%k+1 for j in range(n)]
        chords=[row[2+j%2]*k+k-j//2 for j in range(2*k)]
        vertices=[17*t*k+2-rim[j]-rim[j-1]-chords[j%(2*k)] for j in range(n)]
        incident=[v for v in vertices]
        for j,w in enumerate(rim):
            incident[j]+=w
            incident[(j+1)%n]+=w
        for j,w in enumerate(chords):
            incident[j]+=w
            incident[j+2*k]+=w
        assert set(incident)=={17*t*k+2}
        out.append((vertices,rim,chords))
    assert sorted(v for V,_,_ in out for v in V)==list(range(6*t*k+1,10*t*k+1))
    assert sorted(v for _,R,C in out for v in R+C)==list(range(1,6*t*k+1))
    return out


def test(tmax):
    for t in range(2,31):
        for k in range(1,40,2):
            lift(t,k)
    print("Harary checks passed for all 580 pairs with 2<=t<=30 and odd 1<=k<=39.")
    for t in range(2,tmax+1):
        for v in [False,True]:
            make(t,v)
    print("Both conventions checked on every t from 2 through",tmax)
    for t in [4,5,6,7]:
        q=t//2 if not t%2 else (t-3)//2
        data=set()
        for p in permutations(range(q)):
            for z in permutations(range(q)):
                rows=[tuple(row) for row in ranks(t,[p,z])]
                assert sorted(x for row in rows for x in row)==list(range(6*t))
                sums=[v for row in rows for v in vertex_labels(row,11*t-2)]
                assert sorted(sums)==list(range(4*t))
                data.update(permutations(rows))
        assert len(data)==factorial(t)*factorial(q)**2
        print(t,"copies,",len(data),"distinct edge assignments.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use ordinary Python without optimization.")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("copies",type=int,nargs="?")
    parser.add_argument("--cover",type=int,help="odd k to construct t H(3,4k)")
    parser.add_argument("--vertex-first",action="store_true")
    args=parser.parse_args()
    if args.copies is None:
        test(500)
    elif args.cover is not None:
        if args.vertex_first:
            parser.error('Use --cover without --vertex-first.')
        for i,(v,r,c) in enumerate(lift(args.copies,args.cover)):
            print('Copy',i,'vertices',v,'rim',r,'chords',c)
    else:
        print("Endpoints",EDGES)
        for i,(v,e) in enumerate(make(args.copies,args.vertex_first)):
            print("Copy",i,"vertices",v,"edges",e)
