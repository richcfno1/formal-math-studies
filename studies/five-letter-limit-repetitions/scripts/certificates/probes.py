"""Recompute marker offsets from the literal blocks and the recorded seed."""
from gen import blocks, planes, probes
from random import Random
def get(goal,H):
 W=(blocks/f'w{goal}.txt').read_bytes().splitlines()
 marks=[(i,min(j*H,len(x)-H)) for i,x in enumerate(W) for j in range(13)]
 T=[(i,planes(x+y[:H]),(1<<len(x))-1) for i,x in enumerate(W) for j,y in enumerate(W) if i!=j]
 def pick(i,k,probes):
  z=W[i]
  m=0
  for f,B,l in T:
   bad=(l^(1<<k)) if i==f else l
   for d in probes:
    if not bad:break
    for r,u in enumerate(B):
     v=u>>d
     bad&=v if ((z[k+d]>>r)&1) else ~v
   m|=bad
  return m
 rng=Random(975)
 candidates=list(dict.fromkeys([H-1,0,*[int(H*t/13) for t in range(1,13)],*rng.sample(range(1,H-1),100)]))
 worst=0
 for i,k in marks:
  p=[]
  for t in candidates:
   p.append(t)
   if not pick(i,k,p):break
  if pick(i,k,p):
   hits=pick(i,k,p)
   raise ValueError(('unresolved marker',i,k,hits.bit_count(),(hits&-hits).bit_length()-1))
  worst=max(worst,len(p))
 if probes[goal] != candidates[:worst]: raise ValueError(('probe list',goal))
 print(goal,worst,candidates[:worst])
if __name__=='__main__':
 get(45,4420)
 get(46,1430)
