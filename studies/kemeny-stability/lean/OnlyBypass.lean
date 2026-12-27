import Mutation

/-! Rigidity of the longest cycle after a single redirection. -/

namespace Kemeny

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {f : V → V} {i j : V}

/-- If only one vertex is lost, the new edge must bypass exactly that
vertex. Its old successor needs an incoming edge from another root. -/
theorem change_only_bypass (hf : Tour f) (h : j ≠ f i)
    (hc : (roots (change f i j)).card + 1 = Fintype.card V) : j = f (f i) := by
  have hmiss := change_omits hf h
  have he : roots (change f i j) = univ.erase (f i) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun e => hmiss (e ▸ hx), mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ _), card_univ, ← hc, Nat.add_sub_cancel]
  have hne : f i ≠ i := fun e => hmiss (e.symm ▸ change_root hf i j)
  have hnext : f (f i) ∈ roots (change f i j) := by
    rw [he]
    exact mem_erase.mpr ⟨hf.bijective.1.ne hne, mem_univ _⟩
  obtain ⟨x, hx, hpred⟩ := mem_image.mp (roots_subset_image _ hnext)
  by_cases hxi : x = i
  · subst x
    exact (change_self _ _ _).symm.trans hpred
  · rw [change_ne hxi] at hpred
    exact (hmiss (hf.bijective.1 hpred ▸ hx)).elim

end Kemeny
