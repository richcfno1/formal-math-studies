import Euler

namespace Avoid
namespace Lengths
variable {C : Lengths} {o : Bool} {i j d a b c : I} {x y : ℕ}

theorem facing (hx : x ≤ C.l i) (hy : y ≤ C.l j)
    (h : C.loc o i x = C.loc (!o) j y ∨ C.graph.Adj (C.loc o i x) (C.loc (!o) j y)) :
    x+C.l j ≤ y+1 ∨ y+C.l i ≤ x+1 ∨ (i=j ∧ x+y ≤ C.l j+1 ∧ C.l j ≤ x+y+1) := by
  rw [C.reflect o j (x := C.l j - y) (by omega)] at h
  have := loc_near hx (by omega) h
  grind

structure Plan (C : Lengths) (d a b c : I) (x y : ℕ) : Prop where
  frame : C.Frame d a b c
  cut : x+y=C.l d
  near : x ≤ y
  apart : x+C.l a+2 ≤ y ∨ y+2 ≤ x+C.l a
  gap : x+C.l a+2 ≤ y+C.l b+C.l c
  ends : y+2 ≤ x+C.l a+C.l b+C.l c

set_option maxHeartbeats 1200000

theorem parallel (h : C.Plan d a b c x y) (o : Bool) :
    Apart C.graph C.size (C.run o x d a b c) (C.run (!o) y d b c a) := by
  intro t ht hu
  rw [← not_or]
  intro clash
  obtain ⟨⟨⟨da,db,dc,ab,ac,bc⟩,_,size⟩,cut,xy,apart,gap,ends⟩ := h
  have ha := C.ok a
  have hb := C.ok b
  have hc := C.ok c
  have hd := C.ok d
  have ad := Ne.symm da
  have bd := Ne.symm db
  have cd := Ne.symm dc
  have ba := Ne.symm ab
  have ca := Ne.symm ac
  have cb := Ne.symm bc
  unfold run at clash
  split_ifs at clash <;>
    have e := facing (by omega) (by omega) clash <;>
    rcases e with e|e|⟨eq,e1,e2⟩ <;>
    first | contradiction | omega

theorem launch (h : C.Plan d a b c x y) (o : Bool) :
    ∃ f g, Circuit C.graph C.size (C.loc o d x) f ∧
      Circuit C.graph C.size (C.loc o d x) g ∧ Apart C.graph C.size f g := by
  have cut := h.cut
  have hy := run_circuit (o := !o) h.frame.rotate (x := y) (by omega)
  rw [C.reflect o d cut] at hy
  exact ⟨_,_,run_circuit h.frame (by omega),hy,parallel h o⟩

def Ready (C : Lengths) : Prop :=
  ∀ d x y, x+y=C.l d → x ≤ y → ∃ a b c, C.Plan d a b c x y

theorem enough (h : C.Ready) : Doubly C.graph C.size := by
  intro v
  obtain ⟨i,t,ht,rfl⟩ := C.all_points v
  by_cases le : t ≤ C.l i - t
  · obtain ⟨a,b,c,ok⟩ := h i t (C.l i-t) (by omega) le
    exact launch ok false
  · obtain ⟨a,b,c,ok⟩ := h i (C.l i-t) t (by omega) (by omega)
    have good := launch ok true
    simp only [loc,↓reduceIte,show C.l i-(C.l i-t)=t by omega] at good
    exact good

end Lengths
end Avoid
