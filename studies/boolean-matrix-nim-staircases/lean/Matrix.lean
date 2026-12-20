import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

namespace MatrixNim
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {s t : Finset V} {E : V → V → Prop} {p : V → V} {x y : V}

/-- The line represented by x is nonzero in the remaining submatrix. -/
def Live (E : V → V → Prop) (s : Finset V) (x : V) : Prop :=
  x ∈ s ∧ ∃ y ∈ s, E x y

def trim (E : V → V → Prop) (s : Finset V) : Finset V :=
  s.filter (Live E s)

omit [DecidableEq V] in
theorem mem_trim : x ∈ trim E s ↔ Live E s x :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1,h⟩⟩

theorem missing (s : Finset ℕ) : ∃ k, k ∉ s := by
  by_cases h : s.Nonempty
  · exact ⟨s.max' h + 1, fun e => by have := le_max' s _ e; omega⟩
  · exact ⟨0, fun e => h ⟨_,e⟩⟩

def mex (s : Finset ℕ) := Nat.find (missing s)

theorem mex_zero (s : Finset ℕ) : mex s = 0 ↔ 0 ∉ s := Nat.find_eq_zero _

def gr (E : V → V → Prop) (s : Finset V) : ℕ :=
  mex ((trim E s).attach.image fun x => gr E (s.erase x.val))
termination_by s.card
decreasing_by exact card_erase_lt_of_mem (mem_trim.mp x.property).1

theorem gr_zero : gr E s = 0 ↔ ∀ x, Live E s x → gr E (s.erase x) ≠ 0 := by
  rw [gr, mex_zero]
  constructor
  · intro h x l e
    exact h (mem_image.mpr ⟨⟨x,mem_trim.mpr l⟩,mem_attach _ _,e⟩)
  · intro h u
    obtain ⟨⟨x,l⟩,_,e⟩ := mem_image.mp u
    exact h x (mem_trim.mp l) e

structure Board (E : V → V → Prop) (side : V → Bool) : Prop where
  symm : ∀ ⦃x y⦄, E x y → E y x
  across : ∀ ⦃x y⦄, E x y → side x ≠ side y

def Same (E : V → V → Prop) (s t : Finset V) : Prop :=
  ∀ x y, E x y → ((x ∈ s ∧ y ∈ s) ↔ (x ∈ t ∧ y ∈ t))

omit [DecidableEq V] in
theorem Same.live (h : Same E s t) : Live E s x ↔ Live E t x := by
  constructor
  · rintro ⟨a,y,b,d⟩
    obtain ⟨c,e⟩ := (h x y d).mp ⟨a,b⟩
    exact ⟨c,y,e,d⟩
  · rintro ⟨a,y,b,d⟩
    obtain ⟨c,e⟩ := (h x y d).mpr ⟨a,b⟩
    exact ⟨c,y,e,d⟩

theorem Same.erase (h : Same E s t) (x : V) : Same E (s.erase x) (t.erase x) := by
  intro a b d
  have := h a b d
  simp only [mem_erase]
  grind

theorem Same.value {s t : Finset V} (h : Same E s t) : gr E s = gr E t := by
  rw [gr, gr.eq_1 E t]
  congr 1
  ext z
  constructor
  · intro u
    obtain ⟨⟨x,l⟩,_,rfl⟩ := mem_image.mp u
    exact mem_image.mpr ⟨⟨x,mem_trim.mpr (h.live.mp (mem_trim.mp l))⟩,mem_attach _ _,
      (Same.value (h.erase x)).symm⟩
  · intro u
    obtain ⟨⟨x,l⟩,_,rfl⟩ := mem_image.mp u
    exact mem_image.mpr ⟨⟨x,mem_trim.mpr (h.live.mpr (mem_trim.mp l))⟩,mem_attach _ _,
      Same.value (h.erase x)⟩
termination_by s.card
decreasing_by
  · exact card_erase_lt_of_mem (mem_trim.mp l).1
  · exact card_erase_lt_of_mem (h.live.mpr (mem_trim.mp l)).1

theorem trim_value {side : V → Bool} (B : Board E side) (s : Finset V) :
    gr E s = gr E (trim E s) := by
  apply Same.value
  intro x y e
  simp only [mem_trim]
  exact ⟨fun ⟨a,b⟩ => ⟨⟨a,y,b,e⟩,⟨b,x,a,B.symm e⟩⟩, fun ⟨a,b⟩ => ⟨a.1,b.1⟩⟩

end
end MatrixNim
