import Model
import IsoPivot

/-! # A weighted isoperimetric inequality for increasing events -/

namespace Trigger
open Finset

variable {α : Type} [LinearOrder α]

/-- Combine two slice estimates when the difference of their cardinalities
is at most half the size of a slice. -/
theorem iso_combine {N a b W₀ W₁ T₀ T₁ D T : ℝ}
    (hN : 0 ≤ N) (hab : a ≤ b) (hgap : 2 * b ≤ 2 * a + N)
    (h₀ : N * T₀ ≥ 4 * (N - a) * W₀)
    (h₁ : N * T₁ ≥ 4 * (N - b) * W₁)
    (hd : 0 ≤ D) (hwd : W₁ - W₀ ≤ D) (ht : T₀ + T₁ + D ≤ T) :
    2 * N * T ≥ 4 * (2 * N - (a + b)) * (W₀ + W₁) := by
  have hpay : 2 * (b - a) * (W₁ - W₀) ≤ N * D :=
    (mul_le_mul_of_nonneg_left hwd (by linarith only [hab] : 0 ≤ 2 * (b - a))).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hgap]) hd)
  linarith only [h₀, h₁, hpay, mul_le_mul_of_nonneg_left ht hN]

/-- A nontrivial increasing event in a one-bit cube has one pivotal bit.
Its first pivotal bit costs two. -/
theorem iso_small (V : Finset α) (E : Finset (Finset α)) (w : Finset α → ℝ)
    (hs : E ⊆ V.powerset) (hu : ∀ s ∈ E, ∀ t ∈ V.powerset, s ⊆ t → t ∈ E)
    (hw : ∀ s, 0 ≤ w s) (hv : V.card ≤ 1) :
    (V.powerset.card : ℝ) * (∑ s ∈ E, w s * toll (pv E s).card) ≥
      4 * ((V.powerset.card : ℝ) - E.card) * ∑ s ∈ E, w s := by
  by_cases h : ∅ ∈ E
  · have hfull : E = V.powerset :=
      Subset.antisymm hs fun _ ht => hu ∅ h _ ht (empty_subset _)
    subst E
    rw [sub_self, mul_zero, zero_mul]
    refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun s _ => mul_nonneg (hw s) ?_)
    unfold toll
    split <;> positivity
  rcases eq_empty_or_nonempty E with he | ⟨s, he⟩
  · simp [he]
  have hns : s.Nonempty := ne_empty_iff_nonempty.mp (fun hz => h (hz ▸ he))
  obtain ⟨i, hi⟩ := hns
  have hiV := mem_powerset.mp (hs he) hi
  have hV : V = {i} :=
    eq_singleton_iff_unique_mem.mpr ⟨hiV, fun j hj => card_le_one.mp hv j hj i hiV⟩
  subst V
  have hE : E = {{i}} := by
    refine eq_singleton_iff_unique_mem.mpr
      ⟨hu _ he _ (mem_powerset_self _) (mem_powerset.mp (hs he)), ?_⟩
    intro t ht
    rcases subset_singleton_iff.mp (mem_powerset.mp (hs ht)) with rfl | h'
    · exact (h ht).elim
    · exact h'
  subst E
  have hp : pv {{i}} {i} = {i} := by
    ext j
    simp [pv]
  simp [card_powerset, hp, toll]
  linarith

/-- An increasing event under an antitone weight has conditional expected
pivotal toll at least four times its uniform failure probability, stated
without division to include empty events and zero weights. -/
theorem iso (V : Finset α) (E : Finset (Finset α)) (w : Finset α → ℝ)
    (hs : E ⊆ V.powerset) (hu : ∀ s ∈ E, ∀ t ∈ V.powerset, s ⊆ t → t ∈ E)
    (hw : ∀ s, 0 ≤ w s) (ha : ∀ s t, s ⊆ t → w t ≤ w s) :
    (V.powerset.card : ℝ) * (∑ s ∈ E, w s * toll (pv E s).card) ≥
      4 * ((V.powerset.card : ℝ) - E.card) * ∑ s ∈ E, w s := by
  induction V using Finset.strongInductionOn generalizing E w with
  | _ V ih =>
    rcases le_or_gt V.card 1 with hv | hv
    · exact iso_small V E w hs hu hw hv
    obtain ⟨i, hi, hgap⟩ := small_gap hs hv
    have hL : lowerEvent E i ⊆ (V.erase i).powerset := by
      intro s h
      obtain ⟨he, hn⟩ := in_lowerEvent.mp h
      exact mem_powerset.mpr (subset_erase.mpr ⟨mem_powerset.mp (hs he), hn⟩)
    have hU : upperEvent E i ⊆ (V.erase i).powerset := by
      intro s h
      obtain ⟨he, hn⟩ := in_upperEvent.mp h
      have hsV := (insert_subset_iff.mp (mem_powerset.mp (hs he))).2
      exact mem_powerset.mpr (subset_erase.mpr ⟨hsV, hn⟩)
    have hLU : lowerEvent E i ⊆ upperEvent E i := by
      intro s h
      obtain ⟨he, hn⟩ := in_lowerEvent.mp h
      exact in_upperEvent.mpr ⟨hu s he _ (mem_powerset.mpr
        (insert_subset hi (mem_powerset.mp (hs he)))) (subset_insert _ _), hn⟩
    have ihL := ih _ (erase_ssubset hi) (lowerEvent E i) w hL (by
      intro s he t ht hst
      have htV := subset_erase.mp (mem_powerset.mp ht)
      exact in_lowerEvent.mpr
        ⟨hu s (in_lowerEvent.mp he).1 t (mem_powerset.mpr htV.1) hst, htV.2⟩) hw ha
    have ihU := ih _ (erase_ssubset hi) (upperEvent E i) (fun s => w (insert i s)) hU (by
      intro s he t ht hst
      have htV := subset_erase.mp (mem_powerset.mp ht)
      exact in_upperEvent.mpr ⟨hu _ (in_upperEvent.mp he).1 _
        (mem_powerset.mpr (insert_subset hi htV.1)) (insert_subset_insert i hst), htV.2⟩)
      (fun _ => hw _) (fun _ _ h => ha _ _ (insert_subset_insert i h))
    rw [cube_card_split hi, event_card_split E i, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_add, event_sum_split E i w]
    refine iso_combine (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hLU))
      ?_ ihL ihU ?_ (split_weight hLU w ha) (split_toll E i w hw)
    · exact_mod_cast hgap
    · exact sum_nonneg fun _ _ => hw _

end Trigger
