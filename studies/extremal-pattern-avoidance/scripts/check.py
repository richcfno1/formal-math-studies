"""Direct finite checks for the pattern XYYZ_1...Z_qX. Plain Python 3."""

def partitions(word,q,forbid):
    """Split word into exactly q nonempty consecutive pieces."""
    if q==1:
        return bool(word) and (forbid is None or word not in forbid)
    if forbid is None:
        return len(word)>=q
    for i in range(1,len(word)-q+2):
        head=word[:i]
        if head not in forbid and partitions(word[i:],q-1,forbid | {head}):
            return True
    return False

def contains(word,q,strict):
    n=len(word)
    for i in range(n):
        for a in range(1,(n-i-2-q)//2+1):
            x=word[i:i+a]
            j=i+a
            for b in range(1,(n-i-2*a-q)//2+1):
                y=word[j:j+b]
                if word[j+b:j+2*b]!=y or strict and x==y:
                    continue
                left=j+2*b
                r=word.find(x,left+q)
                while r!=-1:
                    if partitions(word[left:r],q,{x,y} if strict else None):
                        return True
                    r=word.find(x,r+1)
    return False

def run(q,n,strict):
    cap=(q+2)*(q+3)//2+2 if strict else q+3
    letters="0123456789"[:n]
    terminal="".join(c*cap for c in letters)
    assert not contains(terminal,q,strict)
    current="0"
    for c in terminal[1:]:
        for b in letters:
            if not contains(current+b,q,strict):
                break
        else:
            raise AssertionError("Premature stop")
        assert b==c
        current+=b
    assert current==terminal
    for p in range(len(current)+1):
        for b in letters:
            assert contains(current[:p]+b+current[p:],q,strict)
    return len(current)-1,(len(current)+1)*len(letters)

if __name__=="__main__":
    data=[]
    for q in [1,2,3]:
        for n in [1,2,3,4]:
            for strict in [False,True]:
                m,attempts=run(q,n,strict)
                row=f"q={q} n={n} strict={strict} steps={m} blocked={attempts}"
                data.append(row)
                print(row,flush=True)
    data.append("PASS. All 24 finite cases checked.")
    print(data[-1])
