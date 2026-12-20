import Overlap
namespace SixN

def part (u : Stream) (r : Nat) (e f : Bool) (i : Nat) :=
  if i=0 then f else if r+i<2 then !f else (u (r+i-2) ^^ e)

noncomputable def tailAt (u : Stream) (m : Nat) (e f : Bool) :=
  part u (slot u m e f) e f

def Match (u : Stream) (m : Nat) (f : Bool) (h : Nat) :=
  ∀ i<h, tailAt u m false f i = tailAt u m true f i

variable {u : Stream} {m p i h n : Nat} {e f t : Bool}

theorem match_one (u : Stream) (m : Nat) (f : Bool) : Match u m f 1 := by
  intro i a
  rw [show i=0 by omega]
  rfl

theorem forward (b : Mirror u m e) (c : Closes u m p t) (a : m+i<p) :
    tailAt u m t (u m ^^ e) i=(u (m+i) ^^ e) := by
  have z := overlap b c
  rw [tailAt,part]
  split
  · rename_i r; rw [r,Nat.add_zero]
  split
  · have ht : t=true := by
      by_contra w
      have x : t=false := by cases t <;> first | rfl | exact (w rfl).elim
      subst t
      have := at_least u m (u m ^^ e)
      omega
    have q := c.2.1 (m+i) m (by omega)
    rw [q,xor_swap,ht]
    simp
  rw [c.2.1 (m+i) (p-1-(m+i)) (by omega),
      b (p-1-(m+i)) (slot u m t (u m ^^ e)+i-2) (by omega),
      xor_swap _ e t]
  simp

theorem recent (b : Mirror u m e) (a : Next u m p) (i : Nat) :
    tailAt u p e (u m ^^ e) i=(u (m+i) ^^ e) := by
  rw [tailAt,a.replace b,part]
  split
  · rename_i r; rw [r,Nat.add_zero]
  rw [ite_eq_right (by omega),show m+2+i-2=m+i by omega]

theorem keep_tail (a : Next u m p) (b : Mirror u m e) (hm : 0<m)
    (d : t≠e ∨ f≠(u m ^^ e)) : tailAt u p t f=tailAt u m t f := by
  rw [tailAt,tailAt,a.keep b hm d]

theorem loop_match (a : Next u m p) (b : Mirror u m e) (hm : 0<m)
    (c : Closes u m p e) (q : Match u m f h) (le : h≤p-m ∨ f≠(u m ^^ e)) :
    Match u p f h := by
  intro i hi
  have w (t : Bool) : tailAt u p t f i=tailAt u m t f i := by
    by_cases r : t≠e ∨ f≠(u m ^^ e)
    · rw [keep_tail a b hm r]
    have z : t=e := by by_contra s;exact r (Or.inl s)
    have y : f=(u m ^^ e) := by by_contra s;exact r (Or.inr s)
    subst t f
    have := le.resolve_right (fun g => g rfl)
    rw [recent b a,forward b c (by omega)]
  rw [w,w,q i hi]

theorem switch_match (a : Next u m p) (b : Mirror u m e) (hm : 0<m)
    (c : Closes u m p t) (ne : t≠e) (hh : h≤p-m) :
    Match u p (u m ^^ e) h := by
  intro i hi
  have w : tailAt u p t (u m ^^ e) i=tailAt u p e (u m ^^ e) i := by
    rw [keep_tail a b hm (Or.inl ne),forward b c (by omega),recent b a]
  cases e <;> cases t <;> first | exact w | exact w.symm | exact (ne rfl).elim

end SixN
