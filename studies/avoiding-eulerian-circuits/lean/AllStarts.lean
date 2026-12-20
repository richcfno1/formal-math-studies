import Criterion
import Witness

namespace Avoid
namespace Lengths

def Spread (C : Lengths) := ∃ i j, C.l i + 2 ≤ C.l j

def Interiors (C : Lengths) :=
  ∀ d x y, 0 < x → x+y=C.l d → x ≤ y → C.Feasible d x y

variable {C : Lengths}

theorem hub_arrival {f : ℕ → C.V} (hf : Circuit C.graph C.size (.inl false) f) :
    ∃ a, f (C.l a) = .inl true := by
  have := C.room 0
  have ad := hf.step 0 (by omega)
  rw [hf.first] at ad
  obtain ⟨a,ha⟩ := first_step ad
  have hd := C.room a
  have go := continue_on (k := 0) hf (by omega) hf.first ha (C.l a) le_rfl
  rw [Nat.zero_add,right] at go
  exact ⟨a,go⟩

theorem spread (h : Doubly C.graph C.size) : C.Spread := by
  obtain ⟨f,g,hf,hg,av⟩ := h (.inl false)
  obtain ⟨a,ha⟩ := hub_arrival hf
  obtain ⟨b,hb⟩ := hub_arrival hg
  have r := C.room a
  have p := C.ok a
  rcases delay hg av (by omega) (by omega) (ha.trans hb.symm) with u|u
  · exact ⟨a,b,u⟩
  · exact ⟨b,a,u⟩

theorem hub_plan (hs : C.Spread) (h : C.Interiors) :
    ∃ d a b c, C.Plan d a b c 0 (C.l d) := by
  obtain ⟨i,j,hj⟩ := hs
  obtain ⟨a,_,minim⟩ := Finset.exists_min_image Finset.univ C.l Finset.univ_nonempty
  have small (k : I) := minim k (Finset.mem_univ k)
  have w : C.l a+2 ≤ C.l j := le_trans (Nat.add_le_add_right (small i) 2) hj
  have step (d : I) (wide : C.l a+2 ≤ C.l d) (bound : 2*C.l d+2 ≤ C.size) :
      ∃ d a b c, C.Plan d a b c 0 (C.l d) := by
    have ne : d ≠ a := by intro e; subst d; omega
    have fe : C.Feasible d 0 (C.l d) := ⟨bound,a,ne,by omega,Or.inl (by omega)⟩
    obtain ⟨a,b,c,p⟩ := feasible_plan (by omega) (by omega) fe
    exact ⟨d,a,b,c,p⟩
  by_cases bound : 2*C.l j+2 ≤ C.size
  · exact step j w bound
  let x := (C.l j-C.l a)/2
  let y := C.l j-x
  have hx : 0 < x := by unfold x; omega
  have cut : x+y = C.l j := by unfold y x; omega
  have le : x ≤ y := by unfold y x; omega
  obtain ⟨_,d,ne,_,sp⟩ := h j x y hx cut le
  have room := C.room_two ne
  have dl := small d
  exact step d (by unfold x at *; omega) (by omega)

theorem all_starts : Doubly C.graph C.size ↔ C.Spread ∧ C.Interiors := by
  constructor
  · intro h
    exact ⟨spread h,fun d x y hp cut le => (interior_iff hp cut le).mp (h _)⟩
  · rintro ⟨hs,h⟩ v
    have near (d : I) (x y : ℕ) (cut : x+y=C.l d) (le : x ≤ y) (o : Bool) :
        ∃ f g, Circuit C.graph C.size (C.loc o d x) f ∧
          Circuit C.graph C.size (C.loc o d x) g ∧ Apart C.graph C.size f g := by
      by_cases eq : x = 0
      · subst x
        obtain ⟨e,a,b,c,p⟩ := hub_plan hs h
        rw [C.begins o d e]
        exact launch p o
      · obtain ⟨a,b,c,p⟩ := feasible_plan cut le (h d x y (by omega) cut le)
        exact launch p o
    obtain ⟨i,t,ht,rfl⟩ := C.all_points v
    by_cases lt : t ≤ C.l i-t
    · exact near i t (C.l i-t) (by omega) lt false
    · have e := near i (C.l i-t) t (by omega) (by omega) true
      simp only [loc,↓reduceIte,show C.l i-(C.l i-t)=t by omega] at e
      exact e

end Lengths
end Avoid
