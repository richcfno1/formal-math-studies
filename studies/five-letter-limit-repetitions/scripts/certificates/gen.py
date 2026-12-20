"""Reconstruct the Lean modules for the five-letter morphisms.

The default and --check compare in memory. Only --write replaces Lean sources.
"""
import argparse
from pathlib import Path

blocks = Path(__file__).resolve().parent
lean = blocks.parents[1] / "lean"
rewrite = False

def write(f, s):
 path = lean / "Five" / (f + ".lean")
 data = s.encode("utf-8")
 if not rewrite:
  if path.read_text(encoding="utf-8") != s:
   raise ValueError(f"Generated source mismatch in {path}")
 elif not path.is_file() or path.read_bytes() != data:
  path.parent.mkdir(exist_ok=True, parents=True)
  path.write_bytes(data)

def planes(w):
 return [int(''.join(str((d>>i)&1) for d in w[::-1]),2) for i in range(3)]
def gen(goal,H):
 W=(blocks/f'w{goal}.txt').read_bytes().splitlines()
 assert len(W)==6 and set(b''.join(W))==set(b'01234')
 ns=f"E{goal}"
 s=f'import Five.Checks\n\nnamespace Five.{ns}\n\n'
 for i,w in enumerate(W):
  s+=f'def w{i} : Block := ⟨{len(w)},\n  '+',\n  '.join(map(hex,planes(w)))+'⟩\n\n'
 s+=f'end Five.{ns}\n'
 write(f'{ns}/Data',s)
 imports=''
 for i,x in enumerate(W):
  for j,y in enumerate(W):
   if i==j:continue
   name=f'P{i}{j}'
   imports+=f'import Five.{ns}.{name}\n'
   s=f'''import Five.{ns}.Data

namespace Five.{ns}
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

'''
   items=[]
   for k in range(1,8*H,500):
    t=min(8*H,k+500)
    th=f'pass{i}{j}_{k}'
    s+=f'private theorem {th} : Range w{i} w{j} {k} {t} :=\n  oneRange _ _ {k} {t-k} (by decide +kernel)\n\n'
    items.append(th)
   def chain(xs):
    if len(xs)==1:return xs[0]
    m=len(xs)//2
    return '(merge '+chain(xs[:m])+' '+chain(xs[m:])+')'
   s+=f'theorem safe{i}{j} : Range w{i} w{j} 1 {8*H} :=\n  {chain(items)}\n\nend Five.{ns}\n'
   write(f'{ns}/{name}',s)
 write(f'{ns}/Pairs',imports)

probes={
45:[4419, 0, 340, 680, 1020, 1360, 1700, 2040, 2380, 2720, 3060, 3400, 3740, 4080, 4054, 494, 443, 2446, 514, 2066, 457, 4143, 409, 2147, 2622, 4286, 2286, 627, 2658, 1065, 2190, 3358, 1603, 1943, 3584, 2567, 1312, 1098, 1916, 120],
46:[1429, 0, 110, 220, 330, 440, 550, 660, 770, 880, 990, 1100, 1210, 1320, 1014, 1427, 124, 1211, 1149, 1402, 111, 612, 129, 517, 1329, 1121, 1184, 115, 1036, 103]}
def tables(g,H):
 ns=f'E{g}'
 seq=(blocks/f'w{g}.txt').read_text('ascii').splitlines()[0]
 table=sorted({seq[i:i+p+p//4] for p in [4,40] for i in range(len(seq)-p-p//4+1) if seq[i:i+p//4]==seq[i+p:i+p+p//4]})
 assert len(table)==g
 code='[\n    '+',\n    '.join('['+','.join(w)+']' for w in table)+']'
 start=f'''namespace Five.{ns}
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

'''
 end=f'end Five.{ns}\n'
 s=f'''import Five.{ns}.Data
import Five.Statement
\n'''+start+f'''def c : Code where
  H := {H}
  block i := match i.val with
    | 0 => w0
    | 1 => w1
    | 2 => w2
    | 3 => w3
    | 4 => w4
    | _ => w5
  ds := {probes[g]}
  table := {code}

theorem length : c.table.length = {g} := by decide +kernel

theorem sizes : ∀ a, 12*c.H ≤ (c.block a).len ∧ (c.block a).len ≤ 13*c.H := by
  apply casesSix <;> decide +kernel

theorem small : ∀ d ∈ c.ds, d < c.H := by decide +kernel

theorem proper : ∀ w ∈ c.table, shape w := by decide +kernel

theorem distinct : c.table.Nodup := by decide +kernel

theorem present : ∀ a, represented (c.block a) c.table = true := by
  apply casesSix <;> decide +kernel

'''
 if g==46:s+='theorem shortest : ∀ w ∈ c.table, w.length = 5 := by decide +kernel\n\n'
 else:s+='theorem splitCount : (c.table.filter fun w => w.length == 50).length = 1 ∧\n    (c.table.filter fun w => w.length == 5).length = 44 := by decide +kernel\n\n'
 write(f'{ns}/Code',s+end)
 imports=''
 for i in range(6):
  imports+=f'import Five.{ns}.M{i}\n'
  s=f'import Five.{ns}.Code\n\n'+start
  for j in range(6):
   if i==j:continue
   s+=f'''theorem valid{i}{j} : c.validPair {i} {j} = true := by decide +kernel
theorem found{i}{j} : ∀ a, c.testMarker a {i} {j} = true := by
  apply casesSix <;> decide +kernel

'''
  write(f'{ns}/M{i}',s+end)
 s=imports+f'import Five.{ns}.Pairs\n\n'+start+'''theorem checked : Checked c where
  high := by decide
  size := sizes
  small := small
  proper := proper
  nodup := distinct
  occurs := present
'''
 for name,th in [('pair','valid'),('safe','safe'),('mark','found')]:
  s+=f'  {name} := by\n    apply casesSix <;> apply casesSix <;> intro h\n'
  for i in range(6):
   for j in range(6):
    s+='    · '+('exact False.elim (h rfl)' if i==j else f'exact {th}{i}{j}')+'\n'
 write(f'{ns}/Proof',s+'\n'+end)

if __name__ == "__main__":
 parser = argparse.ArgumentParser(description=__doc__)
 mode = parser.add_mutually_exclusive_group()
 mode.add_argument("--check", action="store_true", help="compare with Lean sources (default)")
 mode.add_argument("--write", action="store_true", help="write regenerated modules under lean/Five")
 args = parser.parse_args()
 rewrite = args.write
 for g, h in ((45,4420),(46,1430)):
  gen(g,h)
  tables(g,h)
  print(g, "regenerated" if rewrite else "checked", "40 certificate modules")
