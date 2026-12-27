import Accounting

/-! Equality at a nontrivial profile and stability under tolerance in local search. -/

namespace Approval
open Finset
noncomputable section
variable {C V : Type} [DecidableEq C] [Fintype V]
variable {W U D : Finset C} {a : ℕ → ℝ} {A : V → Finset C} {r d : ℕ} {ε : ℝ}

theorem loss_zero (hw : Stable a A W) (hD : D ⊆ W) :
    losses a A W U D = 0 ↔
      ∀ j ∈ U \ W, ∀ i ∈ D, score a A W = score a A (replace W i j) := by
  have hx (j : C) (hj : j ∈ U \ W) (i : C) (hi : i ∈ D) :
      0 ≤ score a A W - score a A (replace W i j) :=
    sub_nonneg.mpr (hw _ (hD hi) _ (mem_sdiff.mp hj).2)
  rw [losses, sum_eq_zero_iff_of_nonneg (fun j hj => sum_nonneg (hx j hj))]
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [sum_eq_zero_iff_of_nonneg (hx j hj)]
    simp only [sub_eq_zero]

theorem equality_iff (h : Shape W U r d) (ha : Regular a) (hd : 0 < d)
    (ht : profile a r d < 1) (hw : Stable a A W) :
    welfare A W = profile a r d * welfare A U ↔
      (∀ v, ExactBallot a r d (count W (A v)) (count (W ∩ U) (A v)) (count (U \ W) (A v))) ∧
      (∀ j ∈ U \ W, ∀ i ∈ W, score a A W = score a A (replace W i j)) := by
  have hs : slack a A W U r d (profile a r d) = 0 ↔
      ∀ v, ExactBallot a r d (count W (A v)) (count (W ∩ U) (A v)) (count (U \ W) (A v)) := by
    have hr (v : V) := h.limits (A v)
    rw [slack, sum_eq_zero_iff_of_nonneg (fun v _ => residual_nonneg ha hd
      (profile_pos ha hd _).le le_rfl (hr v).1 (hr v).2.1 (hr v).2.2)]
    simp only [mem_univ, forall_const]
    exact forall_congr' fun v => residual_zero ha hd ht (hr v).1 (hr v).2.1 (hr v).2.2
  have h1 := slack_nonneg (A := A) h ha hd (profile_pos ha hd _).le le_rfl
  have h2 := loss_nonneg (U := U) hw (sdiff_subset (t := U))
  have h3 := loss_nonneg (U := U) hw (inter_subset_left (s₂ := U))
  have hz : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [← sub_eq_zero, ← mul_eq_zero_iff_left hz, accounting h a,
    add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) (mul_nonneg (sub_nonneg.mpr ht.le) h3),
    add_eq_zero_iff_of_nonneg h1 h2, hs, mul_eq_zero_iff_left (sub_pos.mpr ht).ne',
    loss_zero hw sdiff_subset, loss_zero hw inter_subset_left, and_assoc]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hp,hc⟩ j hj i hi
    by_cases hu : i ∈ U
    · exact hc _ hj _ (mem_inter.mpr ⟨hi, hu⟩)
    · exact hp _ hj _ (mem_sdiff.mpr ⟨hi, hu⟩)
  · intro H
    exact ⟨fun j hj i hi => H j hj i (mem_sdiff.mp hi).1,
      fun j hj i hi => H j hj i (mem_inter.mp hi).1⟩

/-- Comparison against a fixed rival only needs swaps into its private part. -/
theorem approximate_bound (h : Shape W U r d) (ha : Regular a) (hd : 0 < d)
    (hw : ∀ j ∈ U \ W, ∀ i ∈ W, score a A (replace W i j) ≤ score a A W + ε) :
    profile a r d * welfare A U ≤ welfare A W + (d + (1 - profile a r d) * r) * ε := by
  have hl (D : Finset C) (hD : D ⊆ W) :
      d * (D.card : ℝ) * (-ε) ≤ losses a A W U D := by
    have hs : ∑ _ ∈ U \ W, ∑ _ ∈ D, -ε = d * (D.card : ℝ) * (-ε) := by
      simp [h.right, mul_assoc]
    rw [← hs]
    exact sum_le_sum fun j hj => sum_le_sum fun i hi => by linarith [hw j hj i (hD hi)]
  have h1 := hl (W \ U) sdiff_subset
  have h2 := hl (W ∩ U) inter_subset_left
  rw [h.left] at h1
  rw [h.2.2] at h2
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0 : ℝ) < d)
  linarith only [accounting h a A (profile a r d), h1, mul_le_mul_of_nonneg_left h2
    (sub_nonneg.mpr (profile_le_one ha hd r)),
    slack_nonneg (A := A) h ha hd (profile_pos ha hd _).le le_rfl]

end
end Approval
