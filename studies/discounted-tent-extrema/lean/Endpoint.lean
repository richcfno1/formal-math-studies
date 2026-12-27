import Series

/-! Universal one-sided estimates. Both apply at the critical discount. -/

noncomputable section
namespace Tent

variable {p x q r : ℝ}

theorem escape (hr : Discount r) (hq : 0 < q) (hc : q ≤ r) (hh : q ≤ 1/2)
    (p : ℝ) (hp : UnitPt p) (hx : UnitPt x) (m : ℕ) :
    2*(2*q)^m * |p-x| ≤ energy r p x + 2*q^m := by
  induction m generalizing p x with
  | zero =>
    rw [pow_zero,pow_zero]
    linarith [(energy_bounds hr p hx).1,distance_max hp hx]
  | succ m ih =>
    have ha := mul_le_mul_of_nonneg_left (distance_step p hx)
      (show 0 ≤ (2*q)^(m+1) by positivity)
    have hl := mul_le_of_le_one_left (loss_range p hx).1
      (pow_le_one₀ (by positivity : 0 ≤ 2*q) (by linarith) (n := m+1))
    have hb := mul_le_mul_of_nonneg_left (ih _ (fold_unit hp) (fold_unit hx)) hq.le
    have ht := mul_le_mul_of_nonneg_right hc (energy_bounds hr (fold p) (fold_unit hx)).1
    rw [energy_step hr p hx,pow_succ,pow_succ]
    rw [pow_succ] at ha hl
    linarith only [ha,hb,hl,ht]

theorem positive_energy (hr : Discount r) (hp : UnitPt p) (hx : UnitPt x)
    (hn : x ≠ p) : 0 < energy r p x := by
  let q := min r (1/2)
  have hq : 0 < q := lt_min hr.1 (by norm_num)
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr hn.symm))
    (by norm_num : (1:ℝ)/2 < 1)
  have hh := escape hr hq (min_le_left _ _) (min_le_right _ _) p hp hx m
  have hs := mul_lt_mul_of_pos_left hm (show 0 < (2*q)^m by positivity)
  rw [← mul_pow,show 2*q*(1/2) = q by ring] at hs
  linarith

theorem shell_lower (hr : Discount r) (hq : 0 < q) (hc : q ≤ r) (hh : q ≤ 1/2)
    (hp : UnitPt p) (hx : UnitPt x) (n : ℕ) (hl : (1/2:ℝ)^n/8 < |p-x|) :
    2*q^4*q^n ≤ energy r p x := by
  have h := escape hr hq hc hh p hp hx (n+4)
  have hs := mul_lt_mul_of_pos_left hl (show 0 < (2*q)^(n+4) by positivity)
  rw [pow_add,pow_add] at h
  rw [pow_add] at hs
  have he : (2*q)^n*(1/2:ℝ)^n = q^n := by rw [← mul_pow]; ring_nf
  linarith only [h,hs,congrArg (fun a : ℝ => a*q^4) he]

theorem accumulate (hr : Discount r) (hc : 1/2 ≤ r) (hp : UnitPt p) (hx : UnitPt x)
    (n : ℕ) (hh : |p-x| ≤ (1/2:ℝ)^n/4) :
    energy r p x ≤ 4*(2*r)^n * buffer p x + 2/(1-r)*r^n := by
  induction n generalizing p x with
  | zero =>
    rw [pow_zero,pow_zero]
    linarith [(energy_bounds hr p hx).2,(buffer_bounds hp x).1]
  | succ n ih =>
    have hs := ih (fold_unit hp) (fold_unit hx)
      (by rw [pow_succ] at hh; linarith [fold_lip p x])
    have hm := mul_le_mul_of_nonneg_left hs hr.1.le
    have hq := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := n+1)
    have ha := charge (by linarith : |p-x| ≤ 1/4)
    have hl : 1 ≤ (2*r)^(n+1) := one_le_pow₀ (by linarith)
    have hd := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ (2*r)^(n+1))
    have ht := le_mul_of_one_le_left (loss_range p hx).1 hl
    rw [energy_step hr p hx,pow_succ,pow_succ]
    rw [pow_succ] at hd ht
    linarith only [hm,hd,ht]

theorem shell_upper (hr : Discount r) (hc : 1/2 ≤ r) (hp : UnitPt p) (hx : UnitPt x)
    (n : ℕ) (hh : |p-x| ≤ (1/2:ℝ)^n/4) :
    energy r p x ≤ (1+2/(1-r))*r^n := by
  have hk := accumulate hr hc hp hx n hh
  have hm := mul_le_mul_of_nonneg_left ((buffer_bounds hp x).2.trans hh)
    (show 0 ≤ (2*r)^n from pow_nonneg (by linarith) _)
  have he : (2*r)^n*(1/2:ℝ)^n = r^n := by rw [← mul_pow]; ring_nf
  linarith only [hk,hm,he]

end Tent
