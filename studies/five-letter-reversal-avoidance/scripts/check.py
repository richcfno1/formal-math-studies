"""Independent finite tests. The Lean proofs do not rely on this file."""
from itertools import combinations, product

def table(k):
    t,c = divmod(k,3)
    pairs = (("012","0123"), ("013","0134"), ("014","0142"))
    return tuple(s*(t+1-c) + l*c for s,l in pairs)

def equality_with_gap(w,k):
    for m in range(1,(len(w)-k)//2+1):
        for i in range(len(w)-k-2*m+1):
            if w[i:i+m] == w[i+k+m:i+k+2*m]:
                return True
    return False

def direct(w,k):
    # No orientation assumption. Split the intervening factor into k
    # nonempty images and seek all reversed fragments separately.
    for m in range(1,(len(w)-k)//2+1):
        for i in range(len(w)-k-2*m+1):
            for j in range(i+m+k,len(w)-m+1):
                if w[i:i+m] != w[j:j+m]: continue
                for t in combinations(range(i+m+1,j),k-1):
                    cuts = [i+m,*t,j]
                    if all(w[a:b][::-1] in w for a,b in zip(cuts,cuts[1:])):
                        return True
    return False

def main():
    log=[]
    def record(*args):
        s=' '.join(map(str,args))
        print(s)
        log.append(s)
    # Distinguish the full formula from the singleton restriction on a
    # nonoriented host. A = 0, the gap is 11 2 3 and 11 is reversible.
    assert direct('011230',3) and not equality_with_gap('011230',3)
    count=0
    for k in range(3,82):
        images=table(k)
        assert all(len(v)==k+3 for v in images)
        pairs={(a,b) for x,y in product(images,repeat=2) for a,b in zip(x+y,(x+y)[1:])}
        assert all((b,a) not in pairs for a,b in pairs)
        # A simultaneous boundary at a,r must have matching terminal roles.
        for a in range(1,k+3):
            r=k+3-a
            w=images[0]
            if w[a]==w[r]=='0':
                assert w[a-1]==w[-1]
        count+=1
    record('Block lengths, directed pairs and complementary cuts checked for',count,'parameters.')
    ktests=raw=0
    for k in range(3,13):
        images=table(k)
        for n in range(1,6):
            for w in product(range(3),repeat=n):
                v=''.join(images[a] for a in w)
                has=equality_with_gap(v,k)
                assert has==equality_with_gap(w,0)
                ktests+=1
                if n<=2 and k<=5:
                    assert has==direct(v,k)
                    raw+=1
        if k<7:
            record('k =',k,', images =',*images)
    record('Source square versus coded gap tests:',ktests)
    record('Direct reversal-fragment checks on coded words:',raw)
    record('PASS. All finite checks succeeded.')

if __name__ == '__main__':
    main()
