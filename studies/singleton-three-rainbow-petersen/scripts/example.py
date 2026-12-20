"""Independent checks of the ideal columns, extensions and explicit witnesses."""
from itertools import product

D = set("123")
C = "0123"

def rotate(x,j):
    j %= 6
    return x[j:]+x[:j]


def valid(y):
    return all(y[j]!="0" or (len({y[j-1],y[(j+1)%6]} & D)==2)
               for j in range(6))


def forced(y):
    return "".join("0" if v!="0" else (D-{y[j-1],y[(j+1)%6]}).pop()
                   for j,v in enumerate(y))


def extends(u,v):
    return all(x=="0" or x==y for x,y in zip(u,v))


def check_columns():
    entries = ["".join(v) for v in product(C, repeat=6)]
    legal = [y for y in entries if valid(y)]
    ideals = [(forced(y),y) for y in legal if y.count("0")==3]
    expected = [(rotate(x,i),rotate(x,i+3)) for x in ["030102","020103"] for i in range(6)]
    assert sorted(ideals)==sorted(expected)
    aligned = 0
    for x,y in ideals:
        for v in legal:
            if v.count("0")>=2 and extends(forced(v),x):
                assert extends(y,v)
                aligned += 1
        neighbors = [(p,q) for p,q in ideals if
                     all(x[i]!="0" or (p[i]!="0" and p[i]!=y[i]) for i in range(6))]
        assert sorted(neighbors)==sorted((rotate(x,i),rotate(y,i)) for i in [-1,1])
    print(len(entries),"inner words,",len(ideals),"ideal columns,",aligned,"compatible pairs.")


def check(cols, target):
    k=len(cols)
    n=6*k
    u,v=["".join(col[t][j] for j in range(6) for col in cols) for t in [0,1]]
    assert len(u)==len(v)==n and set(u+v)<=set(C)
    for i in range(n):
        assert u[i]!="0" or {u[i-1],u[(i+1)%n],v[i]}==D
        assert v[i]!="0" or {v[i-k],v[(i+k)%n],u[i]}==D
    assert 2*n-(u+v).count("0")==target


def main():
    if not __debug__:
        raise SystemExit("Use ordinary Python without optimization.")
    check_columns()
    check([("003002","110230"),("220310","032011"),("301203","011032")],22)
    print("P(18,3) has a singleton 3-rainbow dominating function of weight 22.")
    for a in range(1,101):
        k=6*a+3
        cols=[(rotate("030102",i),rotate("102030",i)) for i in range(k-2)]
        cols+=[("311121","020301"),("131112","102030")]
        check(cols,6*k+6)
    print("Checked all 100 constructions from k=9 through k=603 in steps of six.")


if __name__=="__main__":
    main()
