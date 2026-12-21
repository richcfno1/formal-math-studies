import Tuples

/-! # Closure of a product of intersection-closed families -/

namespace Orient
open Finset

variable {I J : Type} [DecidableEq I]

def Closed (D : Family I) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ∩ y ∈ D

variable [Fintype I]

/-- Intersect the two witnessing tuples component by component. -/
theorem product_closed (F : J → Family I) (hc : ∀ j, Closed (F j)) :
    Closed (product F) := by
  intro x hx y hy
  obtain ⟨a,ha,hx⟩ := (mem_product _ _).mp hx
  obtain ⟨b,hb,hy⟩ := (mem_product _ _).mp hy
  refine (mem_product _ _).mpr
    ⟨fun j => a j ∩ b j, fun j => hc j _ (ha j) _ (hb j), fun i => ?_⟩
  rw [mem_inter,hx i,hy i]
  constructor
  · rintro ⟨h₁,h₂⟩ j
    exact mem_inter.mpr ⟨h₁ j,h₂ j⟩
  · intro h
    exact ⟨fun j => (mem_inter.mp (h j)).1,fun j => (mem_inter.mp (h j)).2⟩

/-- Intersecting with a row from one factor changes only its entry
in a witnessing tuple. -/
theorem product_stable (F : J → Family I) (hc : ∀ j, Closed (F j))
    {x : Finset I} (hx : x ∈ product F) (j : J) {y : Finset I} (hy : y ∈ F j) :
    x ∩ y ∈ product F := by
  classical
  obtain ⟨a,ha,hx⟩ := (mem_product _ _).mp hx
  let b (k : J) := if k = j then a k ∩ y else a k
  have hb (k : J) : b k ∈ F k := by
    by_cases he : k = j
    · subst k
      simpa [b] using hc j _ (ha j) _ hy
    · simpa [b,he] using ha k
  refine (mem_product _ _).mpr ⟨b,hb,fun i => ?_⟩
  rw [mem_inter,hx i]
  constructor
  · rintro ⟨h₁,h₂⟩ k
    unfold b
    split
    · exact mem_inter.mpr ⟨h₁ k,h₂⟩
    · exact h₁ k
  · intro h
    have hj : i ∈ a j ∩ y := by simpa [b] using h j
    refine ⟨fun k => ?_, (mem_inter.mp hj).2⟩
    by_cases he : k = j
    · subst k
      exact (mem_inter.mp hj).1
    · simpa [b,he] using h k

end Orient
