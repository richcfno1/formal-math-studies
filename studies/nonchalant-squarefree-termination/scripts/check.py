"""Independent elementary cross-check. Only the Lean theorem covers every length."""
from itertools import product
from pathlib import Path
import re

root = Path(__file__).resolve().parent.parent
P = "abacbcabcbacabacbcabcbabcacbcabcbacabacbcabcbacbc"
Q = "abacbabcacbacabacbcacbacabcbabcabacbcabcb"
keys = "abc acb acb' bac bac' bca bca' cab cab' cba'".split()
T = [Q.translate(str.maketrans('abc',k[:3]))[::(-1 if len(k)==4 else 1)] for k in keys]
T += [Q[:38]+Q[39:],P,P[::-1].translate(str.maketrans('abc','cba'))]
H = ["ABIDFJ","AEGBIJ","AEHCFJ"]
nexts = ["BE","I","F","F","GH","J","B","C","DJ","MAK","BE","AKM",""]
edges = [(i,ord(a)-65) for i,n in enumerate(nexts) for a in n]
triples = [(i,j,k) for i,j in edges for h,k in edges if h==j]
check = re.compile(r"(.+?)\1")
def sf(w):
    return check.search(w) is None
def insert(w,i,x):
    return w[:i]+x+w[i:]
def options(w):
    for i in range(len(w)+1):
        for x in "abc":
            if sf(insert(w,i,x)):
                yield i,x

# Match the displayed data with the source imported by Lean.
def rows(name, fn, stop):
    data = (root/"lean"/(name+".lean")).read_text("utf-8")
    body = data.split("def "+fn+" ",1)[1].split("def "+stop+" ",1)[0]
    return [list(map(int,re.findall(r"\d+",row))) for row in re.findall(r"=> \[([^\]]*)\]",body)]
assert rows("Tiles","tile","startLen")==[[ord(x)-97 for x in w] for w in T]
assert rows("Tiles","pattern","tag")==[[ord(x)-65 for x in g] for g in H]
assert rows("Edges","outgoing","edge")==[[ord(x)-65 for x in g] for g in nexts]
logs=[]
def show(*args):
    t=" ".join(map(str,args)); print(t,flush=True); logs.append(t)

for i,w in enumerate(T):
    assert sf(w)
    for p,a in options(w):
        assert ((p==0 and i!=11) or (p==len(w) and i!=12)
                or (i==10 and (p,a) in [(35,"a"),(38,"b")]))
inner=[(i,x) for i,x in options(T[10]) if 0<i<len(T[10])]
assert inner==[(35,"a"),(38,"b")]
show("Internal successes in tile K",inner)
assert insert(T[10],38,"b")==T[0]
for i,j in edges:
    assert sf(T[i]+T[j])
    assert all(not sf(T[i]+a+T[j]) for a in "abc")
for i,j,k in triples:
    assert sf(T[i]+T[j]+T[k])
for rev in [0,1]:
    words = [w[::-1] if rev else w for w in T]
    for a,i,j in product(range(13),repeat=3):
        m=20 if rev and a==10 else 21
        if a!=i: assert not words[i].startswith(words[a])
        text=words[i]+words[j]
        for p in range(len(words[i])):
            if text[p:p+m]==words[a][:m]:
                assert p==0 and (i==a or {i,a}=={0,10})
show(len(T),"tiles,",len(edges),"pairs,",len(triples),"triples. Both marker directions passed.")
def build(pattern,mask):
    names = "L"+"".join(("K" if b else "A")+H[i][1:] for i,b in zip(pattern,mask))+"M"
    return "".join(T[ord(t)-65] for t in names)

pattern = [0,1,2]
w=build(pattern,[True]*3)
record=[w]
for bits in product([False,True],repeat=3):
    assert sf(build(pattern,bits))
for i in reversed(range(4)):
    assert w==build(pattern,[True]*i+[False]*(3-i))
    assert sf(w)
    ops=list(options(w))
    internal=set(insert(w,p,x) for p,x in ops if 0<p<len(w))
    show("length",len(w),"distinct internal extensions",len(internal),"options",ops)
    if i==0:
        assert not ops
        break
    assert len(internal)>=i
    p,x=max(ops,key=lambda z:(z[0],-ord(z[1])))
    assert p==87+245*(i-1) and x=="b"
    w=insert(w,p,x)
    record.append(w)
print(*record, sep="\n")
show("PASS. All four states checked at every gap against each letter.")
