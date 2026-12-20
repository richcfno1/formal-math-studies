import URT.Basic

namespace URT.Paper
variable {k : Nat}

abbrev Word (k : Nat) := List (Fin k)
abbrev Stream (k : Nat) := Nat → Fin k

def piece (u : Stream k) (i r : Nat) : Word k :=
  List.ofFn (fun j : Fin r => u (i+j.val))

@[simp] theorem length (u : Stream k) (i r : Nat) : (piece u i r).length = r := by
  simp [piece]

theorem join (u : Stream k) (i a b : Nat) :
    piece u i (a+b) = piece u i a ++ piece u (i+a) b := by
  unfold piece
  rw [List.ofFn_add]
  simp [Nat.add_assoc]

def factor (u : Stream k) (w : Word k) : Prop := ∃ i, piece u i w.length = w

def repetition (u : Stream k) (x y z : Word k) : Prop :=
  x ≠ [] ∧ (z=x ∨ z=x.reverse) ∧ factor u (x ++ y ++ z)

theorem fwd_iff (u : Stream k) (i p r : Nat) :
    Fwd u i p r ↔ piece u i r = piece u (i+p) r := by
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro j l _
    simp only [piece,List.getElem_ofFn]
    exact h j (by simpa using l)
  · intro h j hj
    have eq := congrArg (fun w => w[j]?) h
    rw [List.getElem?_eq_getElem (by simpa),List.getElem?_eq_getElem (by simpa)] at eq
    simpa only [piece,List.getElem_ofFn,Option.some.injEq] using eq

theorem rev_iff (u : Stream k) (i p r : Nat) :
    Rev u i p r ↔ piece u i r = (piece u (i+p) r).reverse := by
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro j l _
    rw [List.getElem_reverse]
    simp only [piece,List.length_ofFn,List.getElem_ofFn]
    exact h j (by simpa using l)
  · intro h j hj
    have eq := congrArg (fun w => w[j]?) h
    rw [List.getElem?_eq_getElem (by simpa),List.getElem?_eq_getElem (by simpa),
      List.getElem_reverse] at eq
    simpa only [piece,List.length_ofFn,List.getElem_ofFn,Option.some.injEq] using eq

theorem from_pair {u : Stream k} {x y z : Word k} (h : repetition u x y z) :
    0 < x.length ∧ x.length ≤ (x++y).length ∧ z.length = x.length ∧
      ∃ i, Fwd u i (x++y).length x.length ∨ Rev u i (x++y).length x.length := by
  obtain ⟨hx,e,i,f⟩ := h
  have len : z.length=x.length := by rcases e with rfl|rfl <;> simp
  rw [List.length_append, len,join] at f
  obtain ⟨first,last⟩ := List.append_inj f (by simp)
  rw [List.length_append,join] at first
  have head := List.append_inj_left first (by simp)
  refine ⟨List.length_pos_iff.mpr hx,by simp,len,i,?_⟩
  rw [fwd_iff,rev_iff,head,last]
  rcases e with rfl|rfl <;> simp

theorem to_pair {u : Stream k} {i p r : Nat} (hr : 0 < r) (le : r ≤ p)
    (match' : Fwd u i p r ∨ Rev u i p r) :
    ∃ x y z, repetition u x y z ∧ (x++y).length = p ∧ (x++y++z).length = p+r := by
  refine ⟨piece u i r, piece u (i+r) (p-r), piece u (i+p) r,?_,by simp; omega,by simp; omega⟩
  refine ⟨List.length_pos_iff.mp (by simpa),?_,i,?_⟩
  · rw [fwd_iff,rev_iff] at match'
    rcases match' with e|e
    · exact .inl e.symm
    · exact .inr (by rw [e,List.reverse_reverse])
  · simp only [List.length_append,length]
    rw [show r+(p-r)=p by omega,join,← join u i r (p-r),show r+(p-r)=p by omega]

end URT.Paper
