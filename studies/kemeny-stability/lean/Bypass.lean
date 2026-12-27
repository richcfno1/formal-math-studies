import Mutation

/-! Bypassing the successor of a vertex removes just that successor
from the set of roots. This gives sharp examples in every dimension. -/

namespace Kemeny

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {f : V → V}

omit [DecidableEq V] in
theorem bypass_ne (hf : Tour f) (i : V) (hn : 2 ≤ Fintype.card V) :
    f (f i) ≠ f i := by
  classical
  intro h
  have hi : f i = i := hf.bijective.1 h
  have hs : (univ : Finset V) ⊆ {i} := by
    intro x hx
    apply root_closed_iff.mp (hf.symm ▸ hx) _ (singleton_nonempty _)
    simpa using hi
  have hcard := card_le_card hs
  rw [card_univ, card_singleton] at hcard
  omega

theorem bypass_roots (hf : Tour f) (i : V) (hn : 2 ≤ Fintype.card V) :
    roots (Function.update f i (f (f i))) = univ.erase (f i) := by
  change roots (change f i (f (f i))) = _
  ext x
  rw [mem_erase, and_iff_left (mem_univ x)]
  constructor
  · rintro hx rfl
    exact change_omits hf (bypass_ne hf i hn) hx
  · intro hx
    refine root_closed_iff.mpr fun T ht hc => ?_
    have hi := root_closed_iff.mp (change_root hf i (f (f i))) T ht hc
    have all : x ∈ roots f := hf.symm ▸ mem_univ x
    have h : x ∈ insert (f i) T := by
      apply root_closed_iff.mp all _ (insert_nonempty ..)
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact mem_insert_of_mem (by simpa using hc i hi)
      by_cases he : y = i
      · subst y
        exact mem_insert_self ..
      · exact mem_insert_of_mem (by simpa [change_ne he] using hc y hy)
    exact (mem_insert.mp h).resolve_left hx

/-- Cyclic successor supplies a tour for every positive number of vertices. -/
theorem fin_tour (n : ℕ) [NeZero n] : ∃ f : Fin n → Fin n, Tour f := by
  have hn := NeZero.pos n
  let r : ℕ → Fin n := fun k => ⟨k % n, Nat.mod_lt _ hn⟩
  let f : Fin n → Fin n := fun x => r (x.val + 1)
  refine ⟨f, eq_univ_of_forall fun y => root_closed_iff.mpr fun T ht hc => ?_⟩
  obtain ⟨x, hx⟩ := ht
  have walk (m : ℕ) : r (x.val + m) ∈ T := by
    induction m with
    | zero => simpa [r, Nat.mod_eq_of_lt x.isLt] using hx
    | succ m ih =>
      have h : f (r (x.val + m)) = r (x.val + m.succ) := by
        apply Fin.ext
        simp [f, r, Nat.mod_add_mod, Nat.add_assoc]
      rw [← h]
      exact hc _ ih
  have he : r (x.val + (n - x.val + y.val)) = y := by
    apply Fin.ext
    rw [show x.val + (n - x.val + y.val) = n + y.val by omega]
    simp [r, Nat.mod_eq_of_lt y.isLt]
  exact he ▸ walk (n - x.val + y.val)

end Kemeny
