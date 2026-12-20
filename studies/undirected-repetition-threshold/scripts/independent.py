"""Check finite prefixes using literal substrings. Independent of Lean and its masks."""
from argparse import ArgumentParser
from itertools import count
from certificates.small import DATA
from clocks import masks

def small(k,size):
 a,b,c,d=DATA[k]
 v="1"
 while len(v)<size:
  v="".join(a if x=="1" else b for x in v)
 state=list(range(k))
 out=bytearray(range(1,k))
 for x in v:
  for h in (c if x=="1" else d):
   y=state.pop(int(h)-1)
   state.append(y)
   out.append(y)
   if len(out)>=size:return bytes(out[:size])

def signal(z):
 while z and z%3==0:z//=3
 return int(z%3==2)

def tick(n,t):
 v=t%(n+1)
 z=(t//n+n-t%n)//(n+1)
 if v==0:return signal(z)
 if n<=12:return (z&masks[n][1][v-1]).bit_count()%2
 j=(1+2*(v//4),0,1,2+2*(v//4))[v%4]
 return z>>j&1

def large(k,size):
 n,d=divmod(k-2,3)
 special=(1,4)[:d]
 out=bytearray()
 for t in count():
  u=t%n
  v=t%(n+1)
  x=(tick(n,t)+u+sum(s<u for s in special))%2
  out.extend([2*v+x,2*(n+1)+u,2*v+1-x])
  if u in special:out.append(2*(n+1)+n+special.index(u))
  if len(out)>=size:return bytes(out[:size])

def check(w,k):
 if set(w)!=set(range(k)):raise ValueError(('alphabet',k))
 n=len(w)
 a=k-2
 # For a fixed arm r allow the previous starts through i-r.
 # Keep only the largest such index since smaller indices are safer.
 # When there are no equal (or reversed) disjoint pairs of length r,
 # a longer one is impossible by taking the prefix (or opposite ends).
 for r in range(1,n//2+2):
  last={}
  found=False
  for i in range(r,n-r+1):
   last[w[i-r:i]]=i-r
   x=w[i:i+r]
   j=max(last.get(x,-1),last.get(x[::-1],-1))
   if j>=0:
    found=True
    if i-j<a*r:raise ValueError((k,j,i,r,w[j:j+r],x))
  if not found:return r-1
 raise RuntimeError

def clock_check():
 for n,(m,_) in masks.items():
  R=n+1
  T=2**m
  P=n*R*T
  w=bytes(tick(n,t) if t%R else 2 for t in range(P))
  for t in range(P):
   if t%n<n-1 and w[t]!=w[(t+R)%P]:raise ValueError(('step',n,t))
  for r in range(1,T):
   gap=max(2*r+1,(R*r+3)//4)
   s=n*R*r
   doubled=w+w
   diff=bytes(a!=b for a,b in zip(doubled[:P+gap],(doubled+w)[s:]))
   if bytes(gap) in diff:raise ValueError(('gap',n,r))
  print('Clock',n,'period',P,'displacements',T-1,flush=True)

if __name__=='__main__':
 p=ArgumentParser()
 p.add_argument('--length',type=int,default=4000)
 p.add_argument('--last',type=int,default=64)
 args=p.parse_args()
 if not (22<=args.last<=256 and args.length>=3*args.last+10):
  p.error('Need 22 <= last <= 256 and length >= 3*last+10')
 clock_check()
 for k in range(4,args.last+1):
  w=(small if k<22 else large)(k,args.length)
  r=check(w,k)
  print('k',k,'letters',len(w),'maximum matched arm',r,'first 12',*w[:12],flush=True)
 print('PASS. Literal prefix checks complete.')
