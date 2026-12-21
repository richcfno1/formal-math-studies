import Prediction

/-! # The normalized prediction errors meet all matrix identities -/

namespace BlockBound
open Finset
noncomputable section
variable {Ω I : Type} [Fintype Ω] [LinearOrder I]

theorem coeff_diag (S : Ω → Finset I) (i : I) :
    mean (fun x => coeff S x i * signBit S x i) = variance S i / (1 + variance S i) := by
  have eq : mean (fun x => noise S i x * signBit S x i) = variance S i := by
    calc
      _ = mean (fun x => (noise S i x)^2 + predict S i x * noise S i x) := by
        apply mean_equiv
        intro x
        unfold noise
        ring
      _ = _ := by rw [mean_plus,noise_zero _ _ _ (predict_past S i),add_zero]; rfl
  simp only [coeff,mean,div_mul_eq_mul_div,← sum_div]
  rw [div_right_comm]
  exact congrArg (fun v => v / (1 + variance S i)) eq

theorem coeff_sq (S : Ω → Finset I) (i : I) :
    mean (fun x => (coeff S x i)^2) =
      variance S i / (1 + variance S i) - (variance S i / (1 + variance S i))^2 := by
  calc
    _ = variance S i / (1 + variance S i)^2 := by
      simp only [coeff,variance,mean,div_pow,← sum_div]
      rw [div_right_comm]
    _ = _ := by
      have hn := (var_pos S i).ne'
      field_simp
      ring

theorem coeff_orth (S : Ω → Finset I) (i j : I) (h : i ≠ j) :
    mean (fun x => coeff S x i * coeff S x j) = 0 := by
  rcases lt_or_gt_of_ne h with a | a
  · exact coeff_zero S j _ (earlier_coeff S a)
  simpa only [mul_comm] using coeff_zero S i _ (earlier_coeff S a)

theorem coeff_tri (S : Ω → Finset I) (i j : I) (h : i ≠ j) :
    mean (fun x => coeff S x i * signBit S x j) *
    mean (fun x => coeff S x j * signBit S x i) = 0 := by
  rcases lt_or_gt_of_ne h with a | a
  · apply mul_eq_zero_of_right
    simpa only [mul_comm] using coeff_zero S j _ (earlier_sign S a)
  apply mul_eq_zero_of_left
  simpa only [mul_comm] using coeff_zero S i _ (earlier_sign S a)

theorem noise_second (S : Ω → Finset I) (i : I) (f : Ω → ℝ) (hf : PastFn S i f) :
    mean (fun x => (f x)^2 * (noise S i x)^2) ≤ mean (fun x => (f x)^2) := by
  have hc : PastFn S i (fun x => -2 * (f x)^2 * predict S i x) := by
    intro x y he
    simp only [hf x y he, predict_past S i x y he]
  calc
    _ ≤ mean (fun x => (f x)^2 + (-2 * (f x)^2 * predict S i x) * noise S i x) := by
      apply mean_le
      intro x
      unfold noise
      have h := congrArg (fun t : ℝ => (f x)^2 * t) (signBit_sq S x i)
      nlinarith only [h, sq_nonneg (f x * predict S i x)]
    _ = _ := by rw [mean_plus,noise_zero _ _ _ hc,add_zero]

theorem predict_sq (S : Ω → Finset I) (i : I) (x : Ω) : (predict S i x)^2 ≤ 1 := by
  let c := univ.filter fun y => past S i y = past S i x
  have pos : 0 < (c.card : ℝ) := by
    have h : c.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    exact Nat.cast_pos.mpr (card_pos.mpr h)
  have hl : (∑ _y ∈ c, (-1:ℝ)) ≤ ∑ y ∈ c, signBit S y i := by
    apply sum_le_sum
    intro y _
    unfold signBit absent
    split <;> norm_num
  have hu : (∑ y ∈ c, signBit S y i) ≤ ∑ _y ∈ c, (1:ℝ) := by
    apply sum_le_sum
    intro y _
    unfold signBit absent
    split <;> norm_num
  simp only [sum_const, nsmul_eq_mul] at hl hu
  change ((∑ y ∈ c, signBit S y i) / c.card)^2 ≤ 1
  have ha : -1 ≤ (∑ y ∈ c, signBit S y i) / c.card := by
    rw [le_div_iff₀ pos,mul_comm]
    exact hl
  have hb : (∑ y ∈ c, signBit S y i) / c.card ≤ 1 := by
    rw [div_le_iff₀ pos,mul_comm]
    exact hu
  nlinarith

end
end BlockBound
