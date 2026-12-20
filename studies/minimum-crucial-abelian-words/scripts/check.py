"""Independent finite cross-check using forward words and prefix residues."""
from collections import Counter
def forward(k,n):
    blocks=[]
    for d in reversed(range(k)):
        block=[]
        for j in range(n,2,-1):
            block += [j-1]+[j]*d
        for j in range(n,2,-1):
            block += [j]*(k-1-d-int(d==0 and j==n))
        block += [1]*(k-1)
        blocks.append(block)
    return blocks

def inspect(k,n):
    blocks=forward(k,n)
    word=sum(blocks,[])
    assert len(word)==k*k*(n-1)-k-1
    assert set(word)==set(range(1,n+1))
    freq=[0]*(n+1)
    states={tuple(freq)}
    for a in word:
        freq[a]=(freq[a]+1)%k
        assert tuple(freq) not in states
        states.add(tuple(freq))
    widths=[]
    for x in range(1,n+1):
        p=1 if x==1 else (k-1)*(n-1)+x-2
        v=(word+[x])[-k*p:]
        assert len(v)==k*p
        ref=Counter(v[:p])
        assert all(Counter(v[t:t+p])==ref for t in range(p,len(v),p))
        widths.append(p)
    return states,blocks,widths

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run with assertions enabled")
    counts=[0,0,0]
    for k in range(4,15):
        for n in range(3,25):
            states,blocks,widths=inspect(k,n)
            counts[0]+=1
            counts[1]+=len(states)
            counts[2]+=len(widths)
    _,example,widths=inspect(4,4)
    rows=["4 <= k <= 14, 3 <= n <= 24",
          f"PASS. {counts[0]} words, {counts[1]} prefix vectors, {counts[2]} extensions.",
          "For k=n=4, forward word with layer boundaries",
          "  ".join("".join(map(str,b)) for b in example),
          "Widths for extensions 1,2,3,4 are "+str(widths)]
    print(*rows,sep="\n")
