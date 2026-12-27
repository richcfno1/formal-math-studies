import Control

open Finset
open scoped Classical
noncomputable section
namespace Frustration
variable {E G : Type*} [AddGroup G]
variable {c : E → Spin G} {a : Spin G} {S B D : Finset E} {t u : E → ℝ} {e : ℝ}

theorem pack_reps (c : E → Spin G) (a : Spin G) (S : Finset E) :
    ∃ f : Finset E → Finset E × Finset E,
    Set.InjOn f ↑(reps c a S) ∧
    ∀ B ∈ reps c a S, (f B).1 ∈ atoms c a S ∧
      (f B).2 ∈ reps c unitSpin S ∧ (f B).1 ⊆ B ∧ (f B).2 = B \ (f B).1 := by
  have h (B : Finset E) : ∃ D, B ∈ reps c a S → D ∈ atoms c a S ∧ D ⊆ B := by
    by_cases hb : B ∈ reps c a S
    · obtain ⟨D, hd, hD⟩ := atom_below hb
      exact ⟨D, fun _ => ⟨hd, hD⟩⟩
    · exact ⟨∅, fun h => (hb h).elim⟩
  choose d hd using h
  let f := fun B => (d B, B \ d B)
  have back : ∀ B ∈ reps c a S, (f B).2 ∪ (f B).1 = B :=
    fun B hb => sdiff_union_of_subset (hd B hb).2
  refine ⟨f, fun B hb D hd' hbd => ?_, fun B hb => ?_⟩
  · exact (back B hb).symm.trans ((congrArg (fun p : Finset E × Finset E =>
      p.2 ∪ p.1) hbd).trans (back D hd'))
  · obtain ⟨ha, hsub⟩ := hd B hb
    obtain ⟨hB, hr⟩ := mem_reps.mp hb
    exact ⟨ha, mem_reps.mpr ⟨sdiff_subset.trans hB,
      neutral_diff hsub hr (mem_atoms.mp ha).2.1⟩, hsub, rfl⟩

variable [Fintype G]

theorem defect_lower (c : E → Spin G) (a : Spin G)
    (w : Window S t u) (he : |e| ≤ 1) :
    price c a S t u e * floorFactor t S ≤ ∑ B ∈ reps c a S, term c a S t u e B := by
  rw [price, sum_mul]
  refine (sum_le_sum (fun B hb => term_lower w he hb)).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro B hb
    obtain ⟨hB, h⟩ := mem_atoms.mp hb
    exact mem_reps.mpr ⟨hB, h.1⟩
  · exact fun _ hb _ => term_nonneg c a w he (mem_reps.mp hb).1

theorem defect_upper (c : E → Spin G) (a : Spin G)
    (w : Window S t u) (he : |e| ≤ 1) :
    (∑ B ∈ reps c a S, term c a S t u e B) ≤
    price c a S t u e * cycles c t S * roofFactor t S := by
  obtain ⟨f, hinj, hf⟩ := pack_reps c a S
  let cost := fun p : Finset E × Finset E =>
    shortfall t u e p.1 * doubleWeight t p.2 * roofFactor t S
  have hp : price c a S t u e * cycles c t S * roofFactor t S =
      ∑ p ∈ atoms c a S ×ˢ reps c unitSpin S, cost p := by
    simp only [price, cycles, sum_product, cost, sum_mul, mul_sum]
    rw [sum_comm]
  rw [hp]
  refine sum_le_sum_of_injOn f hinj ?_ ?_ ?_
  · intro p hp'
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hp'
    exact mem_product.mpr ⟨(hf B hb).1, (hf B hb).2.1⟩
  · intro B hb
    obtain ⟨hD, _, hsub, heq⟩ := hf B hb
    unfold cost
    rw [heq]
    exact term_upper w he (mem_reps.mp hb).1 hsub (mem_atoms.mp hD).2
  · intro p hp' _
    obtain ⟨ha, hr⟩ := mem_product.mp hp'
    exact mul_nonneg (mul_nonneg (price_piece_nonneg w he (mem_atoms.mp ha).1)
      (double_nonneg w (mem_reps.mp hr).1)) (zero_le_one.trans (roof_one t S))

theorem gap_factor (c : E → Spin G) (a : Spin G) (w : Window S t u) (e : ℝ) :
    gap c a S t u e * (part c t S * part c u S) =
    ∑ B ∈ reps c a S, term c a S t u e B := by
  have hp := part_pos c (t_window w)
  have hq := part_pos c w
  rw [← replica_identity, gap, corr, corr]
  field_simp

theorem gap_sandwich (c : E → Spin G) (a : Spin G)
    (w : Window S t u) (he : |e| ≤ 1) :
    price c a S t u e * floorFactor t S / (part c t S * part c u S) ≤ gap c a S t u e ∧
    gap c a S t u e ≤ price c a S t u e * cycles c t S * roofFactor t S /
      (part c t S * part c u S) := by
  have hp := mul_pos (part_pos c (t_window w)) (part_pos c w)
  rw [div_le_iff₀ hp, le_div_iff₀ hp, gap_factor c a w]
  exact ⟨defect_lower c a w he, defect_upper c a w he⟩

theorem gap_nonneg (c : E → Spin G) (a : Spin G)
    (w : Window S t u) (he : |e| ≤ 1) : 0 ≤ gap c a S t u e :=
  (div_nonneg (mul_nonneg (price_nonneg c a w he) (floor_pos w).le)
    (mul_pos (part_pos c (t_window w)) (part_pos c w)).le).trans (gap_sandwich c a w he).1

theorem domination (c : E → Spin G) (a : Spin G) (w : Window S t u) :
    |corr c a u S| ≤ corr c a t S := by
  have h := gap_nonneg c a w (e := 1) (by simp)
  have g := gap_nonneg c a w (e := -1) (by simp)
  unfold gap at *
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem gap_zero (c : E → Spin G) (a : Spin G)
    (w : Window S t u) (he : |e| ≤ 1) :
    gap c a S t u e = 0 ↔ price c a S t u e = 0 := by
  obtain ⟨hl, hu⟩ := gap_sandwich c a w he
  constructor
  · intro hg
    rw [hg, div_le_iff₀ (mul_pos (part_pos c (t_window w)) (part_pos c w)), zero_mul] at hl
    exact le_antisymm (nonpos_of_mul_nonpos_left hl (floor_pos w)) (price_nonneg c a w he)
  · intro hm
    rw [hm, zero_mul, zero_mul, zero_div] at hu
    exact le_antisymm hu (gap_nonneg c a w he)

theorem saturation (c : E → Spin G) (a : Spin G)
    (w : Window S t u) (he : |e| ≤ 1) :
    corr c a t S = e * corr c a u S ↔
    ∀ B ∈ atoms c a S, (∏ i ∈ B, t i) = e * ∏ i ∈ B, u i := by
  rw [← sub_eq_zero, ← gap, gap_zero c a w he, price,
    sum_eq_zero_iff_of_nonneg (fun _ h => price_piece_nonneg w he (mem_atoms.mp h).1)]
  simp only [shortfall, sub_eq_zero]

theorem absolute_saturation (c : E → Spin G) (a : Spin G) (w : Window S t u) :
    corr c a t S = |corr c a u S| ↔
    ∃ e : ℝ, |e| = 1 ∧ ∀ B ∈ atoms c a S, (∏ i ∈ B, t i) = e * ∏ i ∈ B, u i := by
  constructor
  · intro h
    rcases le_total 0 (corr c a u S) with hq|hq
    · exact ⟨1, by simp, (saturation c a w (e := 1) (by simp)).mp
        (by rw [one_mul, h, abs_of_nonneg hq])⟩
    · exact ⟨-1, by simp, (saturation c a w (e := -1) (by simp)).mp
        (by rw [neg_one_mul, h, abs_of_nonpos hq])⟩
  · rintro ⟨e, he, hm⟩
    apply le_antisymm _ (domination c a w)
    rw [(saturation c a w he.le).mpr hm]
    exact (le_abs_self _).trans (by rw [abs_mul, he, one_mul])

end Frustration
