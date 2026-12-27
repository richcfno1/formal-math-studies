import Witness

/-! Removing protection in chronological order gives simultaneous prefix minima. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

open scoped Classical

noncomputable def prune (W : J → Finset ℕ) (D : Finset ℕ) (b : ℕ) : ℕ → Finset ℕ
  | 0 => D
  | n+1 =>
    let H := prune W D b n
    if Robust W (H.erase n) b then H.erase n else H

variable {D Z : Finset ℕ}

omit [Fintype J] in
theorem prune_spec (h : Robust W D b) (n : ℕ) :
    Robust W (prune W D b n) b ∧ prune W D b n ⊆ D ∧
      ∀ k ∈ D, n ≤ k → k ∈ prune W D b n := by
  induction n with
  | zero => exact ⟨h,Subset.rfl,fun _ e _ => e⟩
  | succ n ih =>
    rw [prune]
    dsimp only
    split
    · refine ⟨by assumption, (erase_subset ..).trans ih.2.1, fun k hk ge => ?_⟩
      exact mem_erase.mpr ⟨by omega,ih.2.2 k hk (by omega)⟩
    exact ⟨ih.1,ih.2.1,fun k hk ge => ih.2.2 k hk (by omega)⟩

theorem prune_past (hw : Windows W) (h : Robust W D b)
    (hz : Robust W Z b) (sub : Z ⊆ D) (n : ℕ) :
    ∀ l ≤ n, (pastSet (prune W D b n) l).card ≤ (pastSet Z l).card := by
  induction n with
  | zero =>
    intro l hl
    simp [show l = 0 by omega,pastSet]
  | succ n ih =>
    intro l hl
    have hp := prune_spec h n
    rw [prune]
    dsimp only
    split
    next =>
      have cut : ∀ t, pastSet ((prune W D b n).erase n) t ⊆ pastSet (prune W D b n) t :=
        fun _ => filter_subset_filter _ (erase_subset ..)
      by_cases e : l ≤ n
      · exact (card_le_card (cut l)).trans (ih l e)
      have u := (card_le_card (cut n)).trans (ih n le_rfl)
      rw [show l = n+1 by omega,prefix_next,prefix_next,ite_eq_right (notMem_erase _ _)]
      omega
    next refused =>
      by_cases e : l ≤ n
      · exact ih l e
      rw [show l = n+1 by omega]
      exact exchange hw hp.1 refused hz ih (fun k hk lt => hp.2.2 _ (sub hk) lt.le)

def Best (W : J → Finset ℕ) (D : Finset ℕ) (b : ℕ) (H : Finset ℕ) : Prop :=
  H ⊆ D ∧ Robust W H b ∧ ∀ Z ⊆ D, Robust W Z b → H.card ≤ Z.card

theorem prefix_minimum (hw : Windows W) (h : Robust W D b)
    {n : ℕ} (bound : ∀ k ∈ D, k < n) :
    Best W D b (prune W D b n) ∧ ∀ Z ⊆ D, Robust W Z b →
      ∀ t, (pastSet (prune W D b n) t).card ≤ (pastSet Z t).card := by
  have spec := prune_spec h n
  have full : ∀ A ⊆ D, ∀ t ≥ n, pastSet A t = A := by
    intro A sub t ge
    exact filter_true_of_mem (fun k hk => (bound k (sub hk)).trans_le ge)
  have best : Best W D b (prune W D b n) := by
    refine ⟨spec.2.1,spec.1,?_⟩
    intro Z sub hz
    have u := prune_past hw h hz sub n n le_rfl
    rw [full _ spec.2.1 _ le_rfl,full _ sub _ le_rfl] at u
    exact u
  refine ⟨best,?_⟩
  intro Z sub hz t
  rcases le_total t n with e|e
  · exact prune_past hw h hz sub n t e
  rw [full _ spec.2.1 _ e,full _ sub _ e]
  exact best.2.2 _ sub hz

omit [Fintype J] in
theorem more_protection (s : H ⊆ D) (h : Robust W H b) : Robust W D b :=
  fun E he ce => h E (he.mono_right s) ce

theorem all_slots (W : J → Finset ℕ) (b : ℕ) :
    Robust W (slots W univ) b ↔ Feasible W ∅ := by
  refine ⟨nominal, ?_⟩
  intro h E he _
  obtain ⟨f,inj,hf⟩ := h
  exact ⟨f,inj,fun j => ⟨(hf j).1,fun e =>
    disjoint_left.mp he e (mem_biUnion.mpr ⟨j,mem_univ _,(hf j).1⟩)⟩⟩

end Outage
