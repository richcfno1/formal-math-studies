import ConvexBit
import Mathlib.Analysis.Convex.Jensen

namespace BlockBound
open Finset Real

/-- Put weight 1-a at zero and distribute the remaining weight uniformly.
The new mean is one half. -/
theorem scalar_bit_jensen {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (hp : ∀ x, p x ∈ Set.Icc (0:ℝ) 1)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (he : a * mean p = 1 / 2)
    (f : ℝ → ℝ) (hc : ConvexOn ℝ (Set.Icc (0:ℝ) 1) f) (hz : f 0 = 0) :
    f (1 / 2) ≤ a * mean (fun x => f (p x)) := by
  have hn : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : 1 - a + (∑ _ : Ω, a / Fintype.card Ω) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hn.ne']
    exact sub_add_cancel _ _
  have hj := hc.map_add_sum_le (t := univ) (p := p) (q := 0)
    (w := fun _ => a / Fintype.card Ω) (fun _ _ => div_nonneg ha hn.le) hw
    (fun x _ => hp x) (sub_nonneg.mpr ha') (Set.left_mem_Icc.mpr zero_le_one)
  have hs (g : Ω → ℝ) : (∑ x, a / (Fintype.card Ω : ℝ) * g x) = a * mean g := by
    rw [← mul_sum, div_mul_eq_mul_div, mul_div_assoc]
    rfl
  simpa only [smul_eq_mul, hz, mul_zero, zero_add, hs, he] using hj

theorem scalar_bit_rscale {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (a : ℝ) :
    mean (fun x => f x * a) = mean f * a := by
  unfold mean
  rw [← sum_mul, div_mul_eq_mul_div]

/-- The product entropy is at least the input entropy times the input mean. -/
theorem scalar_bit_product {Ω : Type} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ x, p x ∈ Set.Icc (0:ℝ) 1) :
    mean p * mean (fun x => binEntropy (p x)) ≤
      mean (fun x => mean (fun y => binEntropy (p x * p y))) := by
  rw [← scalar_bit_rscale]
  apply mean_le
  intro x
  rw [← mean_scale]
  apply mean_le
  intro y
  have h := Real.strictConcave_binEntropy.concaveOn.2 (hp y)
    (Set.left_mem_Icc.mpr zero_le_one) (hp x).1 (sub_nonneg.mpr (hp x).2)
    (add_sub_cancel _ _)
  simpa only [smul_eq_mul, binEntropy_zero, mul_zero, add_zero] using h

/-- For two independent copies, the loss of binary entropy at a product
is bounded by the loss at the constant probability one half. -/
theorem scalar_bit {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (hp : ∀ x, p x ∈ Set.Icc (0:ℝ) 1) (half : 1/2 ≤ mean p) :
    mean (fun x => Real.binEntropy (p x)) - beta ≤
      mean (fun t : Ω × Ω => Real.binEntropy (p t.1 * p t.2)) := by
  let a := (1 / 2) / mean p
  have hq : 0 < mean p := lt_of_lt_of_le (by norm_num) half
  have ha : 0 ≤ a := div_nonneg (by norm_num) hq.le
  have ha' : a ≤ 1 := (div_le_one hq).mpr half
  have he : a * mean p = 1 / 2 := div_mul_cancel₀ _ hq.ne'
  let H := mean (fun x => binEntropy (p x))
  let G := mean (fun x => mean (fun y => binEntropy (p x * p y)))
  have hH : 0 ≤ H := mean_nonnegative fun x => binEntropy_nonneg (hp x).1 (hp x).2
  -- Diluting both independent copies cannot decrease the loss.
  have hd : H - G ≤ a * H - a ^ 2 * G := by
    have h1 : 1 ≤ (1 + a) * mean p := by linarith only [he, half]
    have h2 : H ≤ (1 + a) * G := by
      calc
        H = 1 * H := (one_mul H).symm
        _ ≤ (1 + a) * mean p * H := mul_le_mul_of_nonneg_right h1 hH
        _ = (1 + a) * (mean p * H) := mul_assoc _ _ _
        _ ≤ (1 + a) * G := mul_le_mul_of_nonneg_left (scalar_bit_product p hp)
          (add_nonneg zero_le_one ha)
    linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha')]
  -- Apply Jensen once in each coordinate of the diluted law.
  have hj (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
      binEntropy (y * (1/2)) - y * Real.log 2 ≤
        a * (mean (fun x => binEntropy (p x * y)) - y * H) := by
    have h := scalar_bit_jensen p hp ha ha' he _ (convex_gap hy) (by simp)
    rw [show (1:ℝ) / 2 * y = y * (1/2) from mul_comm _ _,
      show binEntropy (1/2) = Real.log 2 by rw [one_div, binEntropy_two_inv],
      mean_minus, mean_scale] at h
    exact h
  have h1 := mean_le (fun x => hj (p x) (hp x))
  rw [mean_minus, scalar_bit_rscale, mean_scale, mean_minus, scalar_bit_rscale,
    mean_swap (fun x y => binEntropy (p x * p y))] at h1
  have h2 := hj (1/2) (by norm_num)
  rw [show (1:ℝ)/2 * (1/2) = 1/4 by norm_num] at h2
  have h3 : a * H - a ^ 2 * G ≤ beta := by
    unfold beta
    change _ - mean p * Real.log 2 ≤ a * (G - mean p * H) at h1
    have h4 := mul_le_mul_of_nonneg_left h1 ha
    have h5 : a * mean p * Real.log 2 = 1/2 * Real.log 2 := by rw [he]
    have h6 : a * mean p * (a * H) = 1/2 * (a * H) := by rw [he]
    linarith only [h2, h4, h5, h6]
  rw [mean_pair (fun x y => binEntropy (p x * p y))]
  exact sub_le_comm.mp (hd.trans h3)

end BlockBound
