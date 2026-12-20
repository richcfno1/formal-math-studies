"""Generate a rank table for all 24-symbol overlap-free binary words.
Only the ranks are imported into the proof. Lean verifies every inequality.
"""
from itertools import product
from pathlib import Path
import re,sys
folder=Path(__file__).resolve().parent

def ok(w):
    return not re.search(r'(.)(.*?)\1\2\1',w)

def states(n):
    words=['']
    for i in range(n):
        words=[w+b for w in words for b in '01' if ok(w+b)]
    return words

def forced(w):
    x='0'+w
    return ok(x) and not any(ok(b+x[:11]) for b in '01')

def graph():
    G={}
    for w in states(24):
        succ=[]
        for d,b in product(range(5),'01'):
            if d==0 and b=='1' and forced(w):continue
            x=w[:d]+b+w[d:]
            if ok(x):succ.append(x[:24])
        G[w]=set(succ)
    return G

def certificate():
    G=graph()
    ranks={}
    while len(ranks)<len(G):
        before=len(ranks)
        for w,succ in G.items():
            if w not in ranks and succ<=ranks.keys():
                ranks[w]=max((ranks[v]+1 for v in succ),default=0)
        assert len(ranks)>before
    print('states',len(G),'edges',sum(map(len,G.values())), 'max rank',max(ranks.values()))
    print('forced',sum(forced(w) for w in G))
    entries=sorted((int(w[::-1],2),r) for w,r in ranks.items())
    def tree(data,indent=1):
        if len(data)==1:return str(data[0][1])
        i=len(data)//2
        left,right=tree(data[:i],indent+1),tree(data[i:],indent+1)
        if left==right:return left
        return 'if a < '+str(data[i][0])+' then '+left+'\n'+'  '*indent+'else '+right
    return 'import Enumerator\n\nnamespace Overlap\n\ndef rank (w : Word) : ℕ :=\n  let a := code w\n  '+tree(entries)+'\n\nend Overlap\n'

if __name__=='__main__':
    s=certificate()
    target=folder.parent/'lean'/'Ranking.lean'
    if '--emit' in sys.argv:
        sys.stdout.buffer.write(s.encode('utf8'))
    else:
        assert s==target.read_text('utf8')
        print('Ranking.lean matches the reconstructed table.')
