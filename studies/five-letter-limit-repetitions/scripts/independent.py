"""Independent literal byte-string audit, using no Lean code or bit planes."""
from pathlib import Path
from itertools import permutations
from argparse import ArgumentParser
from collections import Counter
root=Path(__file__).resolve().parent

def guard(ok,*details):
 if not ok:raise ValueError(details)

def limits(w,starts,H,expected):
 # Every p >= 37 starts in exactly one of the bands below. If a repeat
 # reaches exponent 5/4, the two starts have the same first L bytes.
 # Store all starts with the given prefix, also at block boundaries.
 n=len(w)
 found=set()
 def check(i,p,r):
  j=i+p
  if i<starts and w[i:i+r]==w[j:j+r]:
   guard(4*r==p and (j+r==n or w[i+r]!=w[j+r]),i,p,r)
   found.add(w[i:j+r])
 for p in range(1,37):
  r=(p+3)//4
  for i in range(min(starts,n-p-r+1)):check(i,p,r)
 L=10
 while 4*L-3<8*H:
  lo=4*L-3
  # hi exclusive. The next band starts at 16L-3, so include 16L-4.
  hi=min(16*L-3,8*H)
  prev={}
  for j in range(min(n-L+1,starts+hi)):
   key=w[j:j+L]
   lst=prev.get(key)
   if lst is None:prev[key]=[j];continue
   for i in reversed(lst):
    p=j-i
    if p>=hi:break
    if p>=lo and j+(p+3)//4<=n:check(i,p,(p+3)//4)
   lst.append(j)
  L*=4
 guard(len(found)==expected,len(found),expected)
 return found

def verify(g,H,join=None):
 W=(root/f'certificates/w{g}.txt').read_bytes().splitlines()
 guard(len(W)==6 and len(set(W))==6 and all(12*H<=len(w)<=13*H and set(w)==set(b"01234") for w in W))
 marks=[(i,min(j*H,len(w)-H),w[min(j*H,len(w)-H):min((j+1)*H,len(w))])
        for i,w in enumerate(W) for j in range(13)]
 print(g,'H',H,'lengths',*[len(w) for w in W],flush=True)
 unique=set()
 for i,j in permutations(range(6),2):
  if join is not None and (i,j)!=join:continue
  x,y=W[i],W[j]
  z=x+y
  for a,k,m in marks:
   guard(len(m)==H)
   hit=z.find(m,0,len(x)+H-1)
   guard(hit==(k if a==i else -1),i,j,a,k,hit)
   if hit>=0:guard(z.find(m,hit+1,len(x)+H-1)<0)
  F=limits(z,len(x),H,g)
  guard(all(v in x for v in F))
  if not unique:unique=F
  guard(F==unique)
  print('join',i,j,'positions',len(x),'periods',8*H-1,'markers',len(marks),'factors',len(F),flush=True)
 print('lengths',sorted(Counter(map(len,unique)).items()))
 print(' '.join(w.decode() for w in sorted(unique)))
 guard(Counter(map(len,unique))==({5:44,50:1} if g==45 else {5:46}))
if __name__ == "__main__":
 parser=ArgumentParser(description=__doc__)
 parser.add_argument("--goal", type=int, choices=[45,46], help="check just one morphism")
 parser.add_argument("--join", type=int, nargs=2, metavar=("I","J"),
                     help="check one ordered join of distinct block indices in 0..5")
 args=parser.parse_args()
 join=tuple(args.join) if args.join is not None else None
 if join is not None and (len(set(join))!=2 or not set(join)<=set(range(6))):
  parser.error("The join requires two distinct block indices from 0 to 5.")
 for g,H in ((45,4420),(46,1430)):
  if args.goal is None or g==args.goal:
   verify(g,H,join)
 print("PASS. All ordered joins checked." if args.goal is None and join is None
       else "PASS. Selected ordered joins checked.")
