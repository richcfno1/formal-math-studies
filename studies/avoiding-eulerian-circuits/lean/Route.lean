import Theta

namespace Avoid
namespace Lengths

def loc (C : Lengths) (o : Bool) (i : I) (x : ℕ) :=
  C.point i (if o then C.l i - x else x)

theorem reflect (C : Lengths) (o : Bool) (i : I) {x y : ℕ} (h : x+y = C.l i) :
    C.loc (!o) i y = C.loc o i x := by
  cases o <;> simp only [loc,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
    <;> congr 1 <;> omega

theorem begins (C : Lengths) (o : Bool) (i j : I) : C.loc o i 0 = C.loc o j 0 := by
  cases o <;> simp [loc,left,right]

theorem ends (C : Lengths) (o : Bool) (i j : I) :
    C.loc o i (C.l i) = C.loc o j (C.l j) := by
  cases o <;> simp [loc,left,right]

variable {C : Lengths} {o : Bool} {i j : I} {x y : ℕ}

theorem loc_near (hx : x ≤ C.l i) (hy : y ≤ C.l j)
    (h : C.loc o i x = C.loc o j y ∨ C.graph.Adj (C.loc o i x) (C.loc o j y)) :
    x+y ≤ 1 ∨ C.l i+C.l j ≤ x+y+1 ∨ (i=j ∧ x ≤ y+1 ∧ y ≤ x+1) := by
  unfold loc at h
  have d := near (C := C) (i := i) (j := j) (x := if o then C.l i - x else x)
    (y := if o then C.l j - y else y) (by split <;> omega) (by split <;> omega) h
  split at d <;> grind

def move (C : Lengths) (o : Bool) (i : I) (t : ℕ) :=
  (C.loc o i t,C.loc o i (t+1))

theorem each (C : Lengths) (o : Bool) (e : C.E) :
    ∃ z < C.l e.1, Same (C.move o e.1 z) (C.graph.edge e) := by
  rcases e with ⟨i,x,hx⟩
  change ∃ z < C.l i, Same (C.move o i z) (C.point i x,C.point i (x+1))
  cases o
  · exact ⟨x,hx,Or.inl rfl⟩
  · refine ⟨C.l i - x - 1,by omega,Or.inr ?_⟩
    simp only [move,loc,↓reduceIte,Prod.swap_prod_mk,Prod.mk.injEq]
    exact ⟨congrArg _ (by omega),congrArg _ (by omega)⟩

/-- Start on D, go to the near hub, follow A B C and return along D. -/
def run (C : Lengths) (o : Bool) (x : ℕ) (d a b c : I) (t : ℕ) : C.V :=
  if t ≤ x then C.loc o d (x-t)
  else if t ≤ x+C.l a then C.loc o a (t-x)
  else if t ≤ x+C.l a+C.l b then C.loc o b (x+C.l a+C.l b-t)
  else if t ≤ x+C.l a+C.l b+C.l c then C.loc o c (t-(x+C.l a+C.l b))
  else C.loc o d (x+C.l a+C.l b+C.l c+C.l d-t)

variable {d a b c : I}

theorem legA {t : ℕ} (lo : x ≤ t) (hi : t ≤ x+C.l a) :
    C.run o x d a b c t = C.loc o a (t-x) := by
  unfold run
  split
  · rw [show x-t=0 by omega,show t-x=0 by omega]
    exact C.begins o d a
  · rfl

theorem legB {t : ℕ} (lo : x+C.l a ≤ t) (hi : t ≤ x+C.l a+C.l b) :
    C.run o x d a b c t = C.loc o b (x+C.l a+C.l b-t) := by
  by_cases lt : t ≤ x+C.l a
  · rw [legA (by omega) lt, show t-x=C.l a by omega,show x+C.l a+C.l b-t=C.l b by omega]
    exact C.ends o a b
  · have h := C.ok a
    simp [run,hi,lt,show ¬ t ≤ x by omega]

theorem legC {t : ℕ} (lo : x+C.l a+C.l b ≤ t) (hi : t ≤ x+C.l a+C.l b+C.l c) :
    C.run o x d a b c t = C.loc o c (t-(x+C.l a+C.l b)) := by
  by_cases lt : t ≤ x+C.l a+C.l b
  · rw [legB (by omega) lt,show t-(x+C.l a+C.l b)=0 by omega,show x+C.l a+C.l b-t=0 by omega]
    exact C.begins o b c
  · simp [run,hi,lt,show ¬ t ≤ x+C.l a by omega,show ¬ t ≤ x by omega]

theorem legD {t : ℕ} (lo : x+C.l a+C.l b+C.l c ≤ t) :
    C.run o x d a b c t = C.loc o d (x+C.l a+C.l b+C.l c+C.l d-t) := by
  by_cases lt : t ≤ x+C.l a+C.l b+C.l c
  · rw [legC (by omega) lt,show t-(x+C.l a+C.l b)=C.l c by omega,
      show x+C.l a+C.l b+C.l c+C.l d-t=C.l d by omega]
    exact C.ends o c d
  · simp [run,lt, show ¬ t ≤ x+C.l a+C.l b by omega,show ¬ t ≤ x+C.l a by omega,show ¬ t ≤ x by omega]

end Lengths
end Avoid
