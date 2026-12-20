"""Unlabeled triangle-free graphs and certified comparisons, Python 3.10+."""
import argparse
from collections import defaultdict
from itertools import combinations
from math import isqrt

SCALE = 10**14
# Number of unlabeled triangle-free graphs. Cross-check only, https://oeis.org/A006785
COUNTS = (1, 1, 2, 3, 7, 14, 38, 107, 410, 1897, 12172, 105071)


def require(p):
    if not p:
        raise AssertionError("independent check failed")


def canonical(g):
    """Canonical ordered adjacency rows via color refinement and individualization."""
    def refine(parts):
        while True:
            masks = [sum(1 << v for v in c) for c in parts]
            fresh = []
            for cell in parts:
                if len(cell)==1:
                    fresh.append(cell)
                    continue
                block = defaultdict(list)
                for v in cell:
                    block[tuple((g[v] & mask).bit_count() for mask in masks)].append(v)
                fresh.extend(block[key] for key in sorted(block))
            if len(fresh)==len(parts):
                break
            parts = fresh

        # Vertices with equal open neighborhoods may be interchanged freely.
        for i,cell in enumerate(parts):
            candidates = {g[v]:v for v in cell}
            if len(candidates)>1:
                return min(refine(parts[:i] + [[v],[x for x in cell if x!=v]] + parts[i+1:])
                           for v in candidates.values())
        order = [v for cell in parts for v in cell]
        masks = [1 << v for v in order]
        return tuple(sum(1 << j for j,m in enumerate(masks) if g[v]&m) for v in order)

    by_degree = defaultdict(list)
    for v,d in enumerate(g):
        by_degree[d.bit_count()].append(v)
    return refine([by_degree[k] for k in sorted(by_degree)])


def extensions(g):
    """Insert a minimum-degree vertex on an independent neighborhood."""
    n = len(g)
    deg = [d.bit_count() for d in g]
    bit = 1 << n
    for k in range(min(deg,default=-1)+2):
        required = [v for v in range(n) if deg[v]<k]
        if len(required)>k:
            continue
        options = [v for v in range(n) if deg[v]>=k]
        seen = set()
        for subset in combinations(options,k-len(required)):
            vertices = required+list(subset)
            mask = sum(1<<v for v in vertices)
            if any(mask & g[v] for v in vertices):
                continue
            # Choosing another representative of a twin class is redundant.
            key = tuple(sorted(g[v] for v in vertices))
            if key in seen:
                continue
            seen.add(key)
            h = list(g)
            for v in vertices:
                h[v] |= bit
            yield canonical(tuple(h)+(mask,))


def root(t):
    return isqrt(t*SCALE*SCALE)


def all_triples(g):
    """Count each connected three-set once by looking at its three possible edges."""
    squares = [r.bit_count()**2 for r in g]
    low=high=0
    for i,j,k in combinations(range(len(g)),3):
        edges = ((g[i]>>j)&1)+((g[i]>>k)&1)+((g[j]>>k)&1)
        require(edges!=3)
        if edges==2:
            rad = squares[i]+squares[j]+squares[k]
            low += root(rad)
            high += root(rad)+1
    return low,high


def complete(a,b):
    x = ((1 << b)-1) << a
    y = (1 << a)-1
    return canonical((x,)*a+(y,)*b)


def by_parts(a,b):
    lo=hi=0
    for x,y in ((a,b),(b,a)):
        count = y*x*(x-1)//2
        val = root(x*x+2*y*y)
        lo += count*val
        hi += count*(val+1)
    return lo,hi


def checks(limit):
    graphs = {()}
    print("n,classes,unique_balanced_maximum,runner_up_is_next_split",flush=True)
    for n in range(1,limit+1):
        graphs = {child for g in graphs for child in extensions(g)}
        require(len(graphs)==COUNTS[n])
        if n<4:
            continue
        a,b = n//2,n-n//2
        best = complete(a,b)
        second = complete(a-1,b+1)
        require(best in graphs and second in graphs)
        low,high = all_triples(best)
        require((low,high)==by_parts(a,b))
        low2,high2 = all_triples(second)
        rest = max(all_triples(g)[1] for g in graphs if g!=best and g!=second)
        require(low>max(rest,high2))
        print(n,len(graphs),True,low2>rest,sep=",",flush=True)

    for n in range(4,1025):
        a,b=n//2,n-n//2
        low,_ = by_parts(a,b)
        require(low > max(by_parts(i,n-i)[1] for i in range(1,a)))
    print("Checked every complete bipartite split for 4 <= n <= 1024.")


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--limit",type=int,choices=range(4,12),default=10)
    checks(parser.parse_args().limit)
