import Budget

/-! # The two sides of a fixed coordinate -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] [Fintype α] {C : Finset α → Finset α}

theorem pivot_loss (h : ClosedMap C) {j i : α} {t : Finset α}
    (ht : t ∈ event C j) (hi : i ∈ pv (event C j) t) : j ∈ loss C t i := by
  obtain ⟨a,b⟩ := mem_filter.mp ht
  have hj := (subset_erase.mp (mem_powerset.mp a)).2
  refine mem_sdiff.mpr ⟨(flag_zero h hj).2 b, fun hm => (mem_filter.mp hi).2 ?_⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) (mem_powerset.mp a)),
    flag_sub h _ hm⟩

theorem pv_lower (h : ClosedMap C) {j : α} {t : Finset α}
    (ht : t ∈ event C j) :
    ((pv (event C j) t).card : ℝ) ≤ pay C t j := by
  calc
    _ = ∑ _i ∈ pv (event C j) t, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ pv (event C j) t, fee (loss C t i) j :=
      sum_le_sum fun _ hi => fee_one (pivot_loss h ht hi)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => fee_nn _ _

theorem pv_extra (h : ClosedMap C) {j i : α} {t : Finset α}
    (ht : t ∈ event C j) (hi : i ∈ pv (event C j) t)
    (hx : ∃ k ∈ loss C t i, j < k) :
    (pv (event C j) t).card + (1 : ℝ) ≤ pay C t j := by
  let P := pv (event C j) t
  have hn : ((P.erase i).card : ℝ) + 1 = P.card := by
    exact_mod_cast (card_erase_add_one (s := P) hi)
  have hl : ((P.erase i).card : ℝ) ≤ ∑ k ∈ P.erase i, fee (loss C t k) j := by
    rw [← show (∑ _k ∈ P.erase i, (1 : ℝ)) = (P.erase i).card by simp]
    exact sum_le_sum fun k hk => fee_one (pivot_loss h ht (mem_erase.mp hk).2)
  have hsub : P ⊆ t := filter_subset _ _
  have hu : (∑ k ∈ P, fee (loss C t k) j) ≤ pay C t j :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => fee_nn _ _
  rw [← add_sum_erase P _ hi, fee_two (pivot_loss h ht hi) hx] at hu
  change (P.card : ℝ) + 1 ≤ _
  linarith

/-- If a pivot is lost in passing to the upper layer while the flags agree,
the loss on the lower layer includes a later flag. -/
theorem paired_extra (h : ClosedMap C) {j i : α} {t : Finset α}
    (ht : t ∈ event C j) (hi : i ∈ pv (event C j) t)
    (he : flags C (insert j t) = flags C t) :
    (pv (event C j) t).card + (1 : ℝ) ≤ pay C t j ∨
      1 ≤ pay C (insert j t) j := by
  have hj := (subset_erase.mp (mem_powerset.mp (mem_filter.mp ht).1)).2
  have hl := mem_sdiff.mp (pivot_loss h ht hi)
  by_cases hp : j ∈ flags C ((insert j t).erase i)
  · left
    have hdel : ((insert j t).erase i).erase j = t.erase i := by
      rw [erase_right_comm, erase_insert hj]
    have hs : j ∈ loss C ((insert j t).erase i) j :=
      mem_sdiff.mpr ⟨hp, by rw [hdel]; exact hl.2⟩
    obtain ⟨k,hk,hgt⟩ := later h hs
    obtain ⟨k1,k2⟩ := mem_sdiff.mp hk
    rw [hdel] at k2
    apply pv_extra h ht hi
    refine ⟨k, mem_sdiff.mpr ⟨?_, k2⟩, hgt⟩
    rw [← he]
    exact flag_mono h (erase_subset _ _) k1
  · right
    have hi' : i ∈ insert j t := mem_insert_of_mem (mem_filter.mp hi).1
    apply le_trans _ (pay_edge hi' j)
    exact fee_one (mem_sdiff.mpr ⟨by rw [he]; exact hl.1, hp⟩)

theorem active_layer (h : ClosedMap C) {j : α} {t : Finset α}
    (ht : t ∈ event C j) :
    wt C t * toll (pv (event C j) t).card + 2 * wt C (insert j t) ≤
      wt C t * pay C t j + wt C (insert j t) * pay C (insert j t) j + 2 * wt C t := by
  have hp := mul_le_mul_of_nonneg_left (pv_lower h ht) (weight_pos C t).le
  have h₀ := mul_nonneg (weight_pos C (insert j t)).le (pay_nn C (insert j t) j)
  have hm := weight_anti h t _ (subset_insert j t)
  rw [toll]
  by_cases hz : (pv (event C j) t).card = 0
  · rw [ite_eq_left hz]
    linarith
  rw [ite_eq_right hz]
  by_cases he : flags C (insert j t) = flags C t
  · have eq : wt C (insert j t) = wt C t := by rw [wt,wt,he]
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
    rcases paired_extra h ht hi he with hx|hx
    · linarith [mul_le_mul_of_nonneg_left hx (weight_pos C t).le]
    · have hw := mul_le_mul_of_nonneg_left hx (weight_pos C (insert j t)).le
      linarith
  · have hc : (flags C t).card + 1 ≤ (flags C (insert j t)).card :=
      card_lt_card ⟨flag_mono h (subset_insert _ _), fun hb =>
        he (Subset.antisymm hb (flag_mono h (subset_insert _ _)))⟩
    have hs : wt C (insert j t) ≤ 1 / 2^((flags C t).card + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc)
    rw [pow_succ, ← div_div] at hs
    change wt C (insert j t) ≤ wt C t / 2 at hs
    linarith

theorem pair_cost {a : Finset α → ℝ} (h : ClosedMap C) (ha : Decreasing a) (j : α) {t : Finset α}
    (ht : t ∈ (univ.erase j).powerset) :
    (if j ∈ C t then mass C a t * toll (pv (event C j) t).card else 0) +
      2 * (mass C a (insert j t) * bit (flags C (insert j t)) j) ≤
      mass C a t * pay C t j + mass C a (insert j t) * pay C (insert j t) j +
      2 * (mass C a t * bit (flags C t) j) := by
  have hj := (subset_erase.mp (mem_powerset.mp ht)).2
  by_cases he : j ∈ C t
  · have hf := (flag_zero h hj).2 he
    have hg := flag_mono h (subset_insert j t) hf
    have hmem : t ∈ event C j := mem_filter.mpr ⟨ht,he⟩
    simp only [he, ite_true, bit, hf, hg, mul_one, mass, insert_mass h a hmem]
    linarith only [mul_le_mul_of_nonneg_right (active_layer h hmem) (ha.1 (C t))]
  have hf := mt (flag_zero h hj).1 he
  have ht0 := mul_nonneg (mass_nn C ha t) (pay_nn C t j)
  by_cases hs : j ∈ flags C (insert j t)
  · have hl : j ∈ loss C (insert j t) j := mem_sdiff.mpr ⟨hs, by rwa [erase_insert hj]⟩
    have hp := pay_edge (C := C) (mem_insert_self j t) j
    rw [fee_two hl (later h hl)] at hp
    simp [he, bit, hf, hs]
    linarith [mul_le_mul_of_nonneg_left hp (mass_nn C ha (insert j t))]
  · simp [he, bit, hf, hs]
    exact add_nonneg ht0 (mul_nonneg (mass_nn C ha _) (pay_nn C _ _))

end
end Trigger
