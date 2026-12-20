"""Enumerate all assignments on labeled graphs and verify two interior tests exactly."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product


def require(ok):
    if not ok:
        raise AssertionError("independent check failed")


def catalog(n, edges):
    """Count covers by multiplicities of the labels 2, 1 and 0."""
    c = Counter()
    for w in product(range(3),repeat=n):
        if all(w[x]+w[y]>=2 for x,y in edges):
            c[w.count(2),w.count(1),w.count(0)] += 1
    return c


def value(c, p, q):
    return sum(a*p**i*q**j*(1-p-q)**k for (i,j,k),a in c.items())


def tests(n):
    e = Q(1,4*12**n)
    return (e,Q(1,2)),((1-e)/2,e)


def compare(rows, a, b):
    best_a = max(x for x,y,t in rows)
    best_b = max(y for x,y,t in rows)
    require(all(x < best_a or y < best_b for x,y,t in rows))
    require(all((x==best_a)==(t=="star") for x,y,t in rows))
    if b==3:
        require(all((y==best_b)==(t=="triangle") for x,y,t in rows))
    print(a,b,len(rows),sum(x==best_a for x,y,t in rows),
          sum(y==best_b for x,y,t in rows),sep=",")


def five():
    all_edges = list(combinations(range(5),2))
    lex = catalog(5,all_edges[:7])
    fan = catalog(5,[e for e in all_edges if e not in [(1,2),(1,3),(1,4)]])
    diff = lex.copy()
    diff.subtract(fan)
    require({k:v for k,v in diff.items() if v} == {(2,0,3):1,(2,1,2):3,(1,3,1):-1})
    print("Difference coefficients", {k:v for k,v in diff.items() if v})
    small = (Q(1,4),Q(1,2))
    other = (Q(1,3),Q(1,3))
    for params in (small,other,*tests(5)):
        print("p,q =", *params, "   initial =",value(lex,*params),"  rival =",value(fan,*params))
    require(value(fan,*small)-value(lex,*small)==Q(1,1024))
    require(value(lex,*other)-value(fan,*other)==Q(1,81))
    print("n,missing,labeled,first_winners,second_winners")
    for a,b in ((small,other),tests(5)):
        rows = []
        for omit in combinations(all_edges,3):
            c = catalog(5,[e for e in all_edges if e not in omit])
            d = sorted(sum(x in e for e in omit) for x in range(5))
            kind = "star" if d[-1]==3 else "triangle" if d==[0,0,2,2,2] else ""
            rows.append((value(c,*a),value(c,*b),kind))
        compare(rows,5,3)


def atlas():
    import networkx as nx
    sample = nx.graph_atlas_g()
    print("n,missing,unlabeled,first_winners,second_winners")
    for n in range(5,8):
        a,b = tests(n)
        for t in range(3,n-1):
            rows = []
            for d in sample:
                if len(d)!=n or d.number_of_edges()!=t:
                    continue
                g = nx.complement(d)
                require(nx.is_connected(g))
                c = catalog(n,list(g.edges()))
                kind = "star" if max(dict(d.degree).values())==t else (
                    "triangle" if sum(nx.triangles(d).values()) else "")
                rows.append((value(c,*a),value(c,*b),kind))
            compare(rows,n,t)


if __name__ == "__main__":
    five()
    atlas()
