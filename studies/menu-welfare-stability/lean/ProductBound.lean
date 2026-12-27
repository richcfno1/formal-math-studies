import Divergence

/-! Product control at fixed valuation ceiling. -/

open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}
variable {g : ℝ}

def energy (r : ℕ → ℝ) (g : ℝ) (n : ℕ) := ∑ i ∈ range n, (r i - g)^2

def geometric (g : ℝ) (_i : ℕ) := g

theorem geometric_ladder (hg : 1 < g) : Ladder (geometric g) := fun _ => hg

theorem price_geometric (g : ℝ) (n : ℕ) : price (geometric g) n = g^n := by
  simp [price, geometric]

theorem scale_geometric (b g : ℝ) (n : ℕ) :
    scale b (geometric g) n = factor b g ^ n := by
  simp [scale, geometric]

theorem scale_cap (hb : Mix b) (hr : Ladder r) (n : ℕ) : scale b r n ≤ price r n :=
  by
    induction n with
    | zero => simp [scale, price]
    | succ n ih =>
      rw [scale_step,price_step]
      exact mul_le_mul ih (factor_cap hb (hr n)) (zero_le_one.trans (factor_gt hb (hr n)).le)
        (price_pos hr n).le

theorem ratio_cap (hr : Ladder r) (hk : k < n) : r k ≤ price r n := by
  have h := (price_strict hr).monotone
  have h1 := h (Nat.zero_le k)
  rw [price_zero] at h1
  exact (le_mul_of_one_le_left (ratio_pos hr k).le h1).trans
    ((price_step r k).ge.trans (h hk))

theorem energy_nonneg (r : ℕ → ℝ) (g : ℝ) (n : ℕ) : 0 ≤ energy r g n :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem gap_sum (hb : Mix b) (hr : Ladder r) (hg : 1 < g) (he : price r n = g^n) :
    ∑ i ∈ range n, tangentGap b (r i) g =
      factor b g * Real.log (scale b r n / (factor b g ^ n)) := by
  have hP := scale_pos hb hr n
  have hQ := zero_lt_one.trans (factor_gt hb hg)
  have hlog : ∑ i ∈ range n, Real.log (r i) = n * Real.log g := by
    rw [← Real.log_prod (fun i _ => (ratio_pos hr i).ne')]
    change Real.log (price r n) = _
    rw [he,Real.log_pow]
  unfold tangentGap
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
    hlog, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, sub_self,
    mul_zero, sub_zero, Real.log_div hP.ne' (pow_pos hQ _).ne', Real.log_pow]
  unfold scale
  rw [Real.log_prod (fun i _ => (zero_lt_one.trans (factor_gt hb (hr i))).ne')]

theorem scale_energy (hb : Mix b) (hr : Ladder r) (hg : 1 < g) (he : price r n = g^n) :
    factor b g ^ n * ((1-b)*b^2) * energy r g n ≤
      4*(g^n)^2*factor b g*(scale b r n - factor b g ^ n) := by
  have hd := zero_lt_one.trans (factor_gt hb hg)
  have hQ := pow_pos hd n
  have hP := scale_pos hb hr n
  have hs : (1-b)*b^2 * energy r g n ≤
      4*(g^n)^2 * ∑ i ∈ range n, tangentGap b (r i) g := by
    unfold energy
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    have h' := ratio_cap (geometric_ladder hg) h
    rw [price_geometric] at h'
    exact gap_quadratic hb (hr i) hg ((ratio_cap hr h).trans_eq he) h'
  rw [gap_sum hb hr hg he] at hs
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hP hQ)) hQ.le
  rw [mul_sub,mul_div_cancel₀ _ hQ.ne',mul_one] at hl
  linarith only [mul_le_mul_of_nonneg_left hs hQ.le,
    mul_le_mul_of_nonneg_left hl (mul_nonneg (sq_nonneg (g^n)) hd.le)]

theorem scale_bound (hb : Mix b) (hr : Ladder r) (hg : 1 < g) (he : price r n = g^n) :
    factor b g ^ n ≤ scale b r n := by
  have hd := zero_lt_one.trans (factor_gt hb hg)
  have hn := zero_lt_one.trans hg
  have hp := hb.1
  have ha := sub_pos.mpr hb.2
  have h := scale_energy hb hr hg he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg (by positivity) (energy_nonneg _ _ _)).trans h) (by positivity))

theorem scale_rigid (hb : Mix b) (hr : Ladder r) (hg : 1 < g) (he : price r n = g^n)
    (h : scale b r n = factor b g ^ n) (hk : k < n) : r k = g := by
  have hd := zero_lt_one.trans (factor_gt hb hg)
  have hp := hb.1
  have ha := sub_pos.mpr hb.2
  have ht := scale_energy hb hr hg he
  rw [h,sub_self,mul_zero] at ht
  have hz : energy r g n ≤ 0 := nonpos_of_mul_nonpos_right ht (by positivity)
  have hk' : (r k-g)^2 ≤ 0 :=
    (single_le_sum (f := fun i => (r i-g)^2) (fun _ _ => sq_nonneg _) (mem_range.mpr hk)).trans hz
  nlinarith

end Menu
