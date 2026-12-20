"""Generate Lean data for the small alphabets, k = 4,...,21.
The independent Lean checker is in lean/URT/Small. Use Python 3.10 or later.
By default compare the generated text. Only --write modifies the Lean files.
"""
from itertools import product
from pathlib import Path
import argparse

DATA = {
    4: ("12111211212", "11121211211", "31", "12"),
    5: ("121121212", "121121211", "3111", "3112"),
    6: ("1122212", "1122211", "31112", "31131"),
    7: ("121212112121211", "211211112121112", "31", "12"),
    8: ("11212211112122", "12211212121221", "11231", "11313"),
    9: ("11212121121121121", "21212112121112112", "31", "12"),
    10: ("1211121212121211121112111", "2111121121121112111121112", "31", "12"),
    11: ("1121121121121211211", "2121121121121211112", "31", "12"),
    12: ("11211112111121121121211", "21211212112111121121212", "31", "12"),
    13: ("1211212111212121", "2121212111212112", "31", "12"),
    14: ("111211212111211121121", "211211112111212121112", "31", "12"),
    15: ("12121211112112121", "21121212112112112", "31", "12"),
    16: ("1121112111121112112112111211211", "2121112112121112112112111211212", "31", "12"),
    17: ("1211121121121211211", "2111121121121211212", "31", "12"),
    18: ("112112112111211211211", "211112112121211211112", "31", "12"),
    19: ("121112112111212111121", "211112112111212111212", "31", "12"),
    20: ("112121211212111211211112121211", "212121211112111211212112121112", "31", "12"),
    21: ("12111211211112121212121", "21111211211212121212112", "31", "12"),
}


def morph(f, w):
    return "".join(f[int(b)-1] for b in w)


def compose(k, t):
    s = list(range(k))
    for c in t:
        s.append(s.pop(int(c)-1))
    return s


def pack(values, width=1):
    return sum(int(v) << (width*i) for i,v in enumerate(values))


def word(w, c):
    return pack(x==c for x in w)


def conjugacy(k, f, g):
    # Solve H(sigma(g(f(b)))(x)) = sigma(g(b))(H(x)).
    F = [compose(k,morph(g,w)) for w in f]
    G = [compose(k,w) for w in g]
    for y in range(k):
        p = {0:y}
        todo = [0]
        fail = False
        while todo and not fail:
            i = todo.pop()
            for b in range(2):
                x,r = F[b][i],G[b][p[i]]
                if x in p:
                    if p[x]!=r:
                        fail=True
                        break
                else:
                    p[x]=r
                    todo.append(x)
        if not fail and len(set(p.values()))==k:
            return pack([p[i] for i in range(k)],5)
    raise ValueError(("conjugacy",k))


def rule(w):
    n = len(w[0])
    tags = {}
    for x,y in product(w,repeat=2):
        for i in range(n):
            z = (x+y)[i:i+n]
            val = word(z,"2")+(word(z,"3")<<n)
            assert tags.setdefault(val,i)==i
    for m in range(1,50000):
        d = {}
        if all(d.setdefault(t % m,i)==i for t,i in tags.items()):
            break
    else:
        raise ValueError("no synchronization key")
    vals=[n,word(w[0],"2"),word(w[1],"2"),word(w[0],"3"),word(w[1],"3"),m,
          pack((d.get(i,0) for i in range(m)),5)]
    return "⟨"+", ".join(map(hex,vals))+"⟩"


def cover(f,k,d,stop):
    L=len(f[0])
    w=L*L*d
    c=1+(stop+w-1)//w
    assert 2<=c<=3
    allow22=any("22" in x+y for x in f for y in f if x!=f[1] or y!=f[1])
    pieces={"".join(a) for a in product("12",repeat=c) if allow22 or "22" not in "".join(a)}
    for n in range(c+len(pieces)-1,16):
        for a in product("12",repeat=n):
            a="".join(a)
            if not allow22 and "22" in a:
                continue
            if all(b in a for b in pieces):
                return a,c,allow22
    raise ValueError(("cover", k))


def planes(k,t):
    s = list(range(k))
    lines=[[],[],[]]
    for a in t:
        for i,row in enumerate(lines):
            row.append(s[i])
        s.append(s.pop(int(a)-1))
    lines[0].append(s[0])
    lines[1].append(s[1])
    lines[2].extend(s[2:])
    return [[pack((z>>j)&1 for z in row) for row in lines] for j in range((k-1).bit_length())]


def counts(k,t):
    markers=[-1]+[i for i in range(len(t)) if t.startswith("1231",i)]
    N=max(b-a+3 for a,b in zip(markers,markers[1:]))
    assert "33" not in t and all(t[i+2]!="2" for i,x in enumerate(t[:-2]) if x=="3")
    return N


def check(k,L,d,b,N,u,t,starts):
    A=k-2
    B=k+d*L
    low=(1<<starts)-1
    vis=[z[2] for z in planes(k,t)]
    def diff(p):
        z=0
        for x in vis:
            z |= x ^ (x>>p)
        return z
    assert all(t.find("1231",i,i+N)>=0 for i in range(starts))
    for p in range(1,A*B):
        cap=p//A
        if p%d==0 and A<b:
            cap=min(cap,d*(max(0,p-A*b)//(d*A)+1)+A-1)
        test=low
        z=diff(p)
        for j in range(cap+1):
            test &= ~(z>>j)
            if not test:
                break
        assert not test,("forward",k,p,cap,(test&-test).bit_length()-1,u)
    steps=0
    for gap in range(1,(k-3)*(k+N)+1):
        cap=(gap-1)//(k-3)
        test=low
        for j in range(cap+1):
            test &= ~(diff(gap+2*j)>>(cap-j))
            steps+=1
            if not test:
                break
        assert not test,("reverse",k,gap,cap,(test&-test).bit_length()-1,u)
    return steps


def data(k):
    f,g=DATA[k][:2],DATA[k][2:]
    L,d=len(f[0]),len(g[0])
    b=d+(k-1+L-1)//L
    size=(k-1)*(k+L*d)
    u,c,free=cover(f,k,d,size)
    t=morph(g,morph(f,morph(f,u)))
    starts=d*L*L*(len(u)-c+1)
    N=counts(k,t)
    assert N<=d*L
    steps=check(k,L,d,b,N,u,t,starts)
    print(k,L,d,b,N,u,c,starts,len(t),steps)
    return rule(f),rule(g),conjugacy(k,f,g),planes(k,t),u,c,free,N,b


def make(k):
    f,g,perm,ps,u,c,free,N,b=data(k)
    rows=",\n  ".join("⟨"+",".join(map(hex,row))+"⟩" for row in ps)
    return f"""import URT.Small.Test

-- Generated by certificates/small.py from Currie and Mol, Theorem 5.
namespace URT.Small

def config{k} : Config :=
  ⟨{k}, {f},
   {g},
   {hex(perm)}, {word(u,"2")}, {len(u)}, {c}, {str(free).lower()}, {N}, {b}⟩

def masks{k} : List Plane := [
  {rows}]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem checked{k} : config{k}.Checked masks{k} := by
  constructor
  · constructor
    · decide +kernel
    · constructor <;> decide +kernel
    · constructor <;> decide +kernel
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end URT.Small
"""


def output(k, folder, write=False):
    source = make(k)
    path = folder / f"C{k}.lean"
    if write:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(source.encode("utf8"))
    elif path.read_text(encoding="utf8") != source:
        raise ValueError(f"Generated source mismatch in {path}")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="compare with the Lean sources (default)")
    mode.add_argument("--write", action="store_true", help="replace files under lean/URT/Small")
    parser.add_argument("k",type=int,nargs="*",help="one or more sizes from 4 through 21")
    args=parser.parse_args()
    if set(args.k) - set(DATA):
        parser.error("Supported alphabet sizes are 4 through 21.")
    folder = Path(__file__).resolve().parents[2] / "lean" / "URT" / "Small"
    for k in (args.k or DATA):
        output(k,folder,args.write)
    print("Regenerated" if args.write else "Checked",len(args.k or DATA),"substitution certificates.")
