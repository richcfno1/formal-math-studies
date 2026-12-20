from pathlib import Path
import sys
from binary import BINARY, decode
def test(n,blocks):
    q=len(blocks[0]); a=n-1
    def g(s):return ''.join(blocks[int(x)]for x in s)
    bad=set()
    for pair in ['01','10','11']:
        v=decode(g(g(pair)),n)[1]
        planes=[int(''.join(str((x>>j)&1) for x in reversed(v)),2) for j in range(a.bit_length())]
        for e in range(2,min(a+2*q+1,len(v)//(a+1))):
            p=a*e
            same=(1<<(len(v)-p))-1
            for u in planes: same &= ~(u^(u>>p))
            width=1
            while width<e and same:
                h=min(width,e-width)
                same&=same>>h
                width+=h
            if same:bad.add(e)
    return sorted(bad)
if __name__=='__main__':
    old=('010101101101010110110','101010101101101101101')
    assert test(5,old)==[3,11]
    print('Old 5-letter code: equality periods', [4*e for e in test(5,old)])
    for n,b in BINARY.items(): assert test(n,b)==[]
    print('All replacement data pass the local equality tests')
    print('Position-distance pairs:',sum(3*len(b[0])**2*((n-1)*(n-1+2*len(b[0]))-1) for n,b in BINARY.items()))
