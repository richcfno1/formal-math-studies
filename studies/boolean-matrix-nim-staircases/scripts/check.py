"""Independent exact finite checks. No proof module reads this file."""
from itertools import combinations_with_replacement, product
from functools import cache

@cache
def gr(a):
    # Ferrers rows occupy columns 0,...,a_i-1. Omit empty rows.
    if not a:
        return 0
    options={gr(a[:i]+a[i+1:]) for i in range(len(a))}
    options.update(gr(tuple(t-(j<t) for t in a if t-(j<t)>0))
                   for j in range(a[0]))
    return next(i for i in range(1+len(options)) if i not in options)

def mex_test():
    vals=[gr(tuple(range(n,0,-1))) for n in range(1,11)]
    print("Direct mex recursion for U1..U10",vals)
    assert vals==[1,0,1,0,1,0,2,0,2,0]

def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x^=a

@cache
def partitions(mask):
    if not mask:
        return [()]
    i=mask&-mask
    groups=[]
    b=mask
    while b:
        if i&b and b.bit_count()%2==0:
            groups.extend((b,)+p for p in partitions(mask^b))
        b=(b-1)&mask
    return groups

def pairs(n):
    return [p for p in partitions((1<<n)-1) if all(t.bit_count()==2 for t in p)]

def mates(n,p):
    return tuple(next(j for j in bits(next(a for a in p if 1<<i&a)) if j!=i)
                 for i in range(n))

def valid(table,P,Q):
    return all(table[a,b] for a in P for b in Q)

def local(rows,cols,a,b):
    r=[bool(rows[i]&b) for i in bits(a)]
    if not any(r):
        return True
    return all(r) and all(cols[j]&a for j in bits(b))

def transpose(rows):
    return tuple(sum(((r>>j)&1)<<i for i,r in enumerate(rows))
                 for j in range(len(rows)))

def direct_test():
    # A relabelling carries any fixed pairing of a 4-by-4 board to this one.
    # Enumerating all boards therefore suffices for the universal comparison.
    n=4
    P=Q=(3,12)
    p,q=mates(n,P),mates(n,Q)
    count=0
    for data in range(1<<16):
        rows=tuple((data>>(4*i))&15 for i in range(n))
        cols=transpose(rows)
        def works(a,b):
            for i in bits(a):
                if rows[i]&b and (not rows[p[i]]&b or
                        not works(a^(1<<i)^(1<<p[i]),b)):
                    return False
            for j in bits(b):
                if cols[j]&a and (not cols[q[j]]&a or
                        not works(a,b^(1<<j)^(1<<q[j]))):
                    return False
            return True
        t=works(15,15)
        assert t==all(local(rows,cols,a,b) for a in P for b in Q)
        count+=t
    print("4x4 boards with one fixed pairing:",1<<16,"valid:",count)
    assert count==8**4

def thick(rows,cols,P,Q):
    # For each row class require half its members to cover all touched
    # column classes, and impose the dual condition for column classes.
    def enough(r,p,q):
        for a in p:
            cells=list(bits(a))
            neighbours=0
            for i in cells:
                neighbours|=r[i]
            union=sum(b for b in q if neighbours&b)
            if 2*sum(r[i]&union==union for i in cells)<len(cells):
                return False
        return True
    return enough(rows,P,Q) and enough(cols,Q,P)

def ferrers(n):
    pp=pairs(n)
    blocks={a for P in pp for a in P}
    groups=partitions((1<<n)-1)
    count=total=0
    for sizes in combinations_with_replacement(range(n+1),n):
        rows=tuple((1<<i)-1 for i in sizes)
        cols=transpose(rows)
        table={(a,b):local(rows,cols,a,b) for a,b in product(blocks,repeat=2)}
        t=any(valid(table,P,Q) for P,Q in product(pp,repeat=2))
        assert t==any(thick(rows,cols,P,Q) for P,Q in product(groups,repeat=2))
        total+=1
        count+=t
    print(n,"by",n,"Ferrers shapes:",total,"pairable:",count)
    upper=tuple(((1<<n)-1)^((1<<i)-1) for i in range(n))
    cols=transpose(upper)
    table={(a,b):local(upper,cols,a,b) for a,b in product(blocks,repeat=2)}
    pp0=tuple(3<<i for i in range(0,n,2))
    assert [(P,Q) for P,Q in product(pp,repeat=2) if valid(table,P,Q)]==[(pp0,pp0)]
if __name__=="__main__":
    mex_test()
    direct_test()
    for n in (2,4,6):
        ferrers(n)
    print("PASS. All finite checks agree with the Lean development.")
