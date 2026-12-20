"""Recompute the game by uncapped recursion and regenerate the finite Lean data.
Default mode compares the Lean certificate without writing files.
Use --strategy-out FILE to export a human-readable strategy table.
"""
from pathlib import Path
import argparse
from functools import cache
from itertools import product
from collections import Counter
X=(5,)*4+(7,)*7+(10,)*3
k=9
def options(x):
 c=Counter(x);a=sorted(set(c)-{0});u=list(x)
 def f(i,left,rem):
  if left==0:
   yield tuple(u)
  elif left<=rem:
   h=a[i];z=rem-c[h]
   for r in range(max(0,left-z),min(left,c[h])+1):
    u[len(u)-rem:len(u)-rem+c[h]]=[h-1]*r+[h]*(c[h]-r)
    yield from f(i+1,left-r,z)
   u[len(u)-rem:len(u)-rem+c[h]]=[h]*c[h]
 yield from f(0,k,len(x)-c[0])
@cache
def R(x):
 m=100;r=0
 for y in options(x):
  a=R(y)
  if a%2==0:m=min(a+1,m)
  else:r=max(a+1,r)
 return r if m==100 else m
def lowers(x):
 for i,a in enumerate(x):
  if a and (not i or a>x[i-1]):yield x[:i]+(a-1,)+x[i+1:]
def starts(X):
 Q={X}
 for t in range(k+1):
  yield Q
  Q={y for x in Q for y in lowers(x)}

parser=argparse.ArgumentParser()
parser.add_argument("--strategy-out",type=Path,metavar="FILE")
args=parser.parse_args()
root=Path(__file__).resolve().parent.parent
def output(file,text):
 path=root/"lean"/file
 if path.read_text("utf8")!=text:raise ValueError("Mismatch "+file)

print("Direct enumeration with k =",k)
for deficit,group in enumerate(starts(X)):
 print("Deficit",deficit,"count",len(group),"R distribution",sorted(Counter(R(x) for x in group).items()),flush=True)
print("Distinct states evaluated in direct census:",R.cache_info().currsize)
B=set().union(*list(starts(X))[1:])
@cache
def prio(x):
 return (any(i%2 for i in x), len(set(x)),sum(i%2 for i in x),x)
def trunc(x,m):
 return tuple(min(i,m+1) for i in x)
Rset={};q=[]
def add(y,m):
 
 y=trunc(y,m)
 assert R(y)<=m and R(y)%2==0
 if (m,y) not in Rset:Rset[m,y]={};q.append((m,y))
 return m,y
def choose(x,m):
 best=None
 for y in options(x):
  if R(y)%2==1 or R(y)>m:continue
  r=m;z=trunc(y,r)
  if (r,z) in Rset:return add(y,r)
  if best==None or (r,prio(z))<best[0]:best=((r,prio(z)),z)
 assert best,(x,m)
 return add(best[1],best[0][0])
add(X,10)
for x in sorted(B):
 if R(x)%2==0:add(x,8)
 else:choose(x,8)
for row in q:
 m,x=row
 for y in options(x):Rset[row][y]=choose(y,m-2)


def code(x):
 return sum(16**i for i in x)
def pack(v):
 assert all(0<=x<16**12 for x in v)
 return sum(x << (48*i) for i,x in enumerate(v))
def order(x):
 # The Lean enumerator orders choices by increasing numbers selected at height 11,
 # then 10, 9, ..., 1. The encoded selection gives exactly this order.
 return sorted(options(x),key=lambda y:(code(x)-code(y)))
def reply(y,m):
 for z in options(y):
  w=trunc(z,m)
  if (m,w) in Rset:
   u=16*(code(y)-code(z))//15
   assert u%15==9 and (16*code(y)-15*u)//16==code(z)
   return u,w
 raise ValueError((y,m))
def tree(arr,prefix=""):
 if not arr:return ".leaf"
 i=len(arr)//2
 z,rs=arr[i]
 pad=prefix+"  "
 return ("(.node\n"+pad+tree(arr[:i],pad)+f" {z} 0x{rs:x}\n"
         +pad+tree(arr[i+1:],pad)+")")
def drops(x,h,t):
 if not t:yield x
 elif h:
  a=list(x)
  for j in range(min(t,x.count(h))+1):
   if j:a[a.index(h)]-=1
   yield from drops(tuple(a),h-1,t-j)

lean="""import Certificate

namespace Critical
noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

"""
doc=["# Rows use the remaining plies m and the sorted, capped heights.",
     "# Opponent child : selected heap sizes -> capped target of depth m-2.",
     "# Starts are either Safe at depth 8 or have a winning move to a depth-8 target."]
def name(x):return ",".join(map(str,x))
def chosen(u):return name([a for a in range(1,12) for _ in range(u//16**a%16)])
for m in range(0,11,2):
 nodes=[];count=0
 for x in sorted((x for r,x in Rset if r==m),key=code):
  doc.append(f"P{m} [{name(x)}]")
  assert R(x)%2==0 and R(x)<=m
  replies=[]
  for y in order(x):
   assert m>=2
   u,w=reply(y,m-2)
   replies.append(u)
   doc.append(f"  [{name(y)}] : [{chosen(u)}] -> [{name(w)}]")
   count+=1
  nodes.append((code(x),pack(replies)))
 print(f"Layer {m}: {len(nodes)} rows, {count} responses")
 lean+=f"def t{m} : Tree :=\n  "+tree(nodes,"  ")+"\n\n"
 if m==0:lean+="theorem v0 : Valid 0 t0 := base_valid (by decide +kernel)\n\n"
 else:lean+=f"theorem v{m} : Valid {m} t{m} := step_valid v{m-2} (by decide) (by decide +kernel)\n\n"
A=[x for d in range(1,10) for x in drops(X,10,d)]
assert set(A)==B and len(A)==1636
moves=[]
for x in A:
 if (8,trunc(x,8)) in Rset:
  moves.append(0)
  doc.append(f"Safe [{name(x)}] -> [{name(trunc(x,8))}]")
  assert R(x)==8
  print("Lower even position",x)
 else:
  u,w=reply(x,8)
  moves.append(u)
  doc.append(f"Win [{name(x)}] : [{chosen(u)}] -> [{name(w)}]")
  assert R(x)==9
assert R(X)==10 and sum(X)==99
lean+=f"def moves : ℕ := 0x{pack(moves):x}\n\n"
lean+="""
theorem start_check : checkStarts t8 starts moves=true := by decide +kernel
theorem root_check : contains initial t10=true := by decide +kernel

end
end Critical
"""
if args.strategy_out:args.strategy_out.write_bytes(("\n".join(doc)+"\n").encode("utf8"))
output("Strategy.lean",lean)
print("PASS. All finite checks and regeneration complete.")
