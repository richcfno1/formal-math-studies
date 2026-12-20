"""Independent checks for the balanced threshold, Python 3.10+.

The code reads the Lean witness bits, repeats the modular tests using
rational intervals, and tests concrete words by their actual letters.
It neither calls Lean nor serves as input to Lean.
"""
from fractions import Fraction
from math import isqrt, ceil
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]

def witnesses():
    pattern = re.compile(
        r"theorem size(\d+) : Upper (\d+).*?"
        r"g:=⟨(\d+),(\d+),.*?q:=(\d+)\) \(pre:=\[([a-z,]*)\]\).*?"
        r"loop:=\[([a-z,]*)\]\) \(x:=(\d+)\) \(y:=(\d+)\)", re.S)
    data = {}
    for name in sorted((ROOT/'lean').glob('Finite?.lean')):
        for entry in pattern.findall(name.read_text(encoding='utf8')):
            k,d,n,a,q,word,cycle,x,y = entry
            d,n,a,q,x,y = map(int,(d,n,a,q,x,y))
            assert d == int(k) == a+2*n+1 and n >= 4 and d not in data
            assert a == 3-d%2 and q == n+2*(d%2)
            def bits(w):
                z = list(filter(None,w.split(',')))
                assert set(z) <= {'true','false'}
                return ''.join('1' if b=='true' else '0' for b in z)
            data[d] = bits(word),bits(cycle),x,y
    assert set(data) == set(range(11,83))
    for lang in ("main",):
        table={}
        for line in (ROOT/"writeup"/(lang+".md")).read_text("utf8").splitlines():
            if re.match(r"^\| \d+",line):
                row = [part.strip() for part in line.strip("|").split("|")]
                assert len(row)==6
                for i in [0,3]:
                    k=int(row[i])
                    assert k not in table
                    table[k]=(row[i+1],row[i+2])
        assert table=={k:v[:2] for k,v in data.items()}
    print("The table in the note agrees with all 72 Lean direction words.")
    return data

def params(d):
    a = 3-d%2
    n = (d-1-a)//2
    return a,n,n+2*(d%2),2*n*(n+1),d-2

def fraction(bits,t):
    t = Fraction(t)
    for x in bits[::-1]:
        t = (t if x == '0' else 1)/(1+t)
    return t

def interval(bits):
    return sorted((fraction(bits,0),fraction(bits,1)))

def next_pair(cols,b):
    (i,j),(k,l) = cols
    root,child = (i,j),(i+k,j+l)
    return (child,root) if b=='1' else (root,child)

def finite(d,record):
    a,n,q,M,D = params(d)
    word,cycle,x,y = record
    assert cycle and '1' in cycle
    lo,hi = interval(word+cycle*2)
    assert a*(q+lo-1) >= 2*n+3
    assert a!=2 or 2*n*hi <= n+1 or (2*n-2)*lo >= n+1
    N = ((1,q-1),(0,1))
    trials = 0
    for path in (word,cycle):
        start = N
        for j,b in enumerate(path):
            (l,m),(r,s) = N
            assert abs(l*s-m*r)==1
            lo,hi = interval(path[j:]+cycle*2)
            assert 0<lo<hi<1
            for u in range(1,max(2*D,int(D/lo))+1):
                # Check all v in [0,u], including those outside the angular slab.
                trials += u+1
                for v in range(u+1):
                    if (l*u+r*v)%a or (m*u+s*v)%M:
                        continue
                    assert u*hi <= v-1 or u*lo >= v+1, (d,u,v)
            N = next_pair(N,b)
    for (A,B),(C,E) in zip(start,N):
        assert (A-x*C)%a == 0 and (B-y*E)%M == 0
    return trials

def greedy(d,steps):
    a,n,q,M,D = params(d)
    assert n>=40 and a*M>=80*D
    H = 40*D
    def forbidden(N):
        (l,m),(r,s) = N
        earlier = set()
        for u in range(1,isqrt(H-1)+1):
            if (-u*l%a,-u*m%M) in earlier:
                return True
            earlier.add((u*r%a,u*s%M))
        return False
    N = ((1,q-1),(0,1))
    bits = ''
    for _ in range(steps):
        turned = next_pair(N,'1')
        b = '0' if forbidden(turned) else '1'
        N = next_pair(N,b)
        bits += b
        assert not forbidden(N)
        assert 1/3 <= sum(N[1])/sum(N[0]) <= 2
        assert not bits.endswith('00')
    assert a==3 or bits[0]=='1'
    return bits

def letters(d,source,length):
    a,n,q,M,D = params(d)
    lo,hi = interval(source)
    y = q+lo
    rare = [(j*y.denominator)//y.numerator for j in range(length+1)]
    bound = q+hi
    assert rare == [(j*bound.denominator)//bound.numerator for j in range(length+1)]
    # Explicit alternating cycles, without the stride formula of Palette.lean.
    ordinary = []
    for j in range((length+1)//2):
        ordinary.extend((a+2*(j%(n+1)), a+2*(j%n)+1))
    out = []
    for j in range(length):
        if rare[j+1] > rare[j]:
            out.append(rare[j]%a)
        else:
            out.append(ordinary[j-rare[j]])
    return out

def direct(d,w):
    assert set(w) == set(range(d))
    n = len(w)
    D = d-2
    planes = [sum(1<<i for i,c in enumerate(w) if (c>>j)&1)
              for j in range(d.bit_length())]
    attained = False
    for p in range(1,n):
        diff = 0
        for plane in planes:
            diff |= plane ^ (plane >> p)
        same = ((1<<(n-p))-1) & ~diff
        if p==D:
            attained = bool(same)
        need = p//D + 1
        matched = 1
        while matched<need and same:
            more = min(matched,need-matched)
            same &= same >> more
            matched += more
        assert not same, (d,p,need)
    assert attained, d
    # Full balance test on a shorter prefix. All equal-length factors are compared.
    v = w[:160]
    for c in set(v):
        counts = [0]
        for letter in v:
            counts.append(counts[-1]+int(letter==c))
        for j in range(1,len(v)+1):
            diff = [b-a for a,b in zip(counts,counts[j:])]
            assert max(diff)-min(diff) <= 1

def main():
    if not __debug__:
        raise RuntimeError('Run this program with assertions enabled.')
    data = witnesses()
    checks = sum(finite(d,row) for d,row in data.items())
    print('Checked',len(data),'prefix-cycle certificates,',
          sum(len(v[0])+len(v[1]) for v in data.values()),'stages,',checks,'integer pairs.')
    for d,(w,p,_,_) in data.items():
        direct(d,letters(d,w+p*18,4096))
    samples = list(range(83,145))+[199,200,257,258,511,512,999,1000]
    for d in samples:
        direct(d,letters(d,greedy(d,88),max(4096,8*d)))
    print('Letter tests for d=11..144, 199, 200, 257, 258, 511, 512, 999 and 1000.')
    print('Tested all periods on prefixes of length at least 4096. Every sample attained the bound.')
    print('Balance verified directly on all factors of each 160-letter prefix.')
    print('These finite checks do not establish the infinite-word theorem.')

if __name__=='__main__':
    main()
