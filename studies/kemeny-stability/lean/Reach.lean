import Base

/-! Equivalence of the closed-set and orbit formulations. -/

namespace Kemeny

open Finset

variable {V : Type} [Fintype V] {f : V → V} {S : Finset V}

/-- Every nonempty closed set meets the target iff each orbit reaches it.
The hitting time may be zero, including at roots of a forest. -/
theorem hits_iff_iterate : Hits f S ↔ ∀ i, ∃ k : ℕ, f^[k] i ∈ S := by
  classical
  constructor
  · intro h i
    let T := univ.filter fun y => ∃ k : ℕ, f^[k] i = y
    have ht : T.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, 0, rfl⟩⟩
    have hc : ∀ x ∈ T, f x ∈ T := by
      intro x hx
      obtain ⟨k, rfl⟩ := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, k + 1, Function.iterate_succ_apply' _ _ _⟩
    obtain ⟨r, hr, hs⟩ := h T ht hc
    obtain ⟨k, rfl⟩ := (mem_filter.mp hr).2
    exact ⟨k, hs⟩
  · intro h T ht hc
    obtain ⟨i, hi⟩ := ht
    have inside (k : ℕ) : f^[k] i ∈ T := by
      induction k with
      | zero => exact hi
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hc _ ih
    obtain ⟨k, hk⟩ := h i
    exact ⟨_, inside k, hk⟩

theorem tour_iff_iterate : Tour f ↔ ∀ i j, ∃ k : ℕ, f^[k] i = j := by
  simp only [Tour, eq_univ_iff_forall, mem_roots, hits_iff_iterate, mem_singleton]
  exact ⟨fun h i j => h j i, fun h j i => h i j⟩

end Kemeny
