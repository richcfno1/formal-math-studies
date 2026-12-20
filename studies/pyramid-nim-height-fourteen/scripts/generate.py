"""Regenerate the four candidate numeral planes. The Lean proof accepts no
assumptions about this algorithm or about the vertices it enumerates."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
from math import comb
import zlib

N=14
WIDTH=2*N
LIMIT=1<<WIDTH

def fill(depth,total,x,table,counts):
    # Fill bits from most significant to least, in increasing numeric order.
    # Every high prefix has at least as many ones as zeroes minus one.
    if depth:
        if WIDTH-depth-2*total<1 and total+depth>N:
            fill(depth-1,total,2*x,table,counts)
        if total<N:
            fill(depth-1,total+1,2*x+1,table,counts)
        return
    if total!=N:
        raise ValueError("unbalanced")
    # A zero immediately below a one is a candidate first swap.
    corners=(x>>1)&~x
    seen=1
    while corners:
        u=corners&-corners
        corners-=u
        v=u<<1
        while v&x:
            seen|=1<<table[x-v+u]
            v<<=1
        w=u>>1
        while w and not w&x:
            seen|=1<<table[x-2*u+w]
            w>>=1
    k=(~seen&-~seen).bit_length()-1
    table[x]=k
    counts[k-1]+=1

def main():
    table=bytearray(LIMIT)
    counts=Counter()
    fill(WIDTH,0,0,table,counts)
    print("Grundy counts",sorted(counts.items()))
    assert sum(counts.values())==comb(2*N+2,N+1)//(N+2)
    cut=bytes(min(i,12) for i in range(256))
    blocks=[]
    for k in range(4):
        mask=bytearray(LIMIT//8)
        mapbit=bytes((i>>k)&1 for i in cut)
        # Enumerate just the set bits of the output plane.
        bits=table.translate(mapbit)
        j=bits.find(1)
        while j>=0:
            mask[j>>3]|=1<<(j&7)
            j=bits.find(1,j+1)
        blocks.append(mask)
    packed=Path(__file__).resolve().parents[1] / "data" / "planes.zlib"
    raw=b"".join(blocks)
    print("Uncompressed SHA-256",sha256(raw).hexdigest())
    if packed.exists():
        if raw!=zlib.decompress(packed.read_bytes()):
            raise ValueError("different planes")
        print("PASS. All four planes regenerated.")
    else:
        packed.write_bytes(zlib.compress(raw,9))

if __name__=="__main__":
    main()
