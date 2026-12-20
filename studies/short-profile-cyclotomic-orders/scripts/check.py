"""Integer polynomial and transfer certificates. Coefficients in increasing order."""
import re
from pathlib import Path
from itertools import zip_longest
def trim(a):
 while a and a[-1]==0:a.pop()
 return a
def add(a,b,f=1):return trim([x+f*y for x,y in zip_longest(a,b,fillvalue=0)])
def mul(a,b):
 r=[]
 for i,x in enumerate(b):
  if x:r=add(r,[0]*i+a,x)
 return r
def dm(a,b):
 q=[0]*max(0,len(a)-len(b)+1)
 while len(a)>=len(b):
  i=len(a)-len(b);q[i]=a[-1];a=add(a,[0]*i+b,-a[-1])
 return q,a
def M(j):return [1]+[0]*(j-1)+[1]+[0]*(j-1)+[1]
def exp(a,b):
 q,a=dm(a,b);r=[]
 while not a and q:
  r.append(a)
  q,a=dm(q,b)
 return len(r),a
def run(r=37):
 P=[[1]]
 for n in range(1,r):
  a=M(n);P.append(add(mul(a,P[-1]),mul(add(a,[1],-1),P[-3] if n>=3 else []),-1))
 return P


def enum(n):
 # Build a legal partition from smallest to largest, incrementing by one or two.
 out=[0]*(n*(n+1)+1)
 def visit(last,w):
  out[w]+=1
  for i in range(last+1,min(last+2,n)+1):
   visit(i,w+i)
   visit(i,w+2*i)
 visit(0,0)
 return trim(out)

def mod_cert():
 p=[0,0,1]
 K=18
 def rot(a,d):
  return ((a<<(d%K))|(a>>(K-d%K)))&((1<<K)-1)
 for n in range(1,550):
  a=p[-1]^p[-3]
  p.append(p[-1]^rot(a,n)^rot(a,2*n))
 p=p[2:]
 masks=[sum(((x>>((-j)%K))&1)<<j for j in range(K)) for x in p]
 assert all(masks[n]==masks[n+252] for n in range(18,298))
 def bit(n,j):
  return (masks[n]>>(j%K))&1
 def test(n,j):
  return bit(n,j)^bit(n,j+3)^bit(n,j+9)^bit(n,j+12)
 witnesses=[next(j for j in range(K) if
    (bit(n,j)^bit(n,j+6) if n%9==7 else test(n,j))) for n in range(270)]
 changes=[0 if n%9 else next(j for j in range(K) if test(n,j)!=test(n+9,j)) for n in range(270)]
 for file,name,data in [('Table','masks',masks[:270]),('Witness','witnesses',witnesses),('Witness','changes',changes)]:
  s=(Path(__file__).resolve().parents[1]/'lean'/(file+'.lean')).read_text(encoding='utf-8')
  found=re.search(r'def '+name+r' : Array ℕ := #\[([0-9,]+)\]',s)
  assert found and list(map(int,found[1].split(',')))==data
  print(name,len(data),'entries regenerated, maximum',max(data))

def main():
 p=run(40)
 for i in range(13):
  assert enum(i)==p[i]
 print('Direct enumeration and recurrence agree for 0 <= N <= 12')
 E=M(1)
 Q=M(3)
 for i,a in enumerate(p):
  j,r=exp(a,E)
  assert j==i%3
  k=i//3
  F=lambda u:sum((3*v+1)*(-2)**v for v in range(u+1))
  G=sum((3*v+2)*F(v) for v in range(k+1))
  assert r==[[(-2)**k],[F(k)],[0,-G]][j]
  if j==0:
   d=3*(-2)**(k-1)*((k+1)*k//2) if k else 0
   assert dm(a,mul(E,E))[1]==trim([(-2)**k+d,0,0,-d])
  assert exp(a,Q)[0]==int(i%9==7)
 for i in range(0,34,3):
  w=[dm(a,Q)[1] for a in p[i:i+7:3]]
  assert (w[0]==w[1]==w[2])==(i%9==0)
 print('Both exact orders and residues checked for 0 <= N <= 39')
 for i in [1,2,3,6,7,9,16,25,34]:
  print('N',i,'ord_E',exp(p[i],E)[0],'ord_Q',exp(p[i],Q)[0],'mod Q',dm(p[i],Q)[1])
 mod_cert()
 print('PASS')
if __name__=='__main__':
 main()
