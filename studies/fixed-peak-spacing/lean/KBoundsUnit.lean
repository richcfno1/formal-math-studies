import KBoundsMono

namespace Peak
noncomputable section
namespace KB

variable {x y z : ℝ}

theorem ratio_add (hx : 0 ≤ x) (hy : y ≤ 1) (xz : x ≤ z) :
    (x+y)/(1+x) ≤ (z+y)/(1+z) := by
  have hz := hx.trans xz
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr xz)]

theorem ratio_sub (hx : 0 ≤ x) (hy : 0 ≤ y) (xz : x ≤ z) :
    (x-y)/(1+x) ≤ (z-y)/(1+z) := by
  have hz := hx.trans xz
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hy (sub_nonneg.mpr xz)]

theorem ratio_sq (hx : 0 ≤ x) (hy : 0 ≤ y) (xz : x ≤ z) (hz : z ≤ 1) :
    (x-y)/(1+x)^2 ≤ (z-y)/(1+z)^2 := by
  have zp := hx.trans xz
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have p : 0 ≤ 1-x*z := sub_nonneg.mpr
    ((mul_le_mul (xz.trans hz) hz zp (by norm_num : (0:ℝ) ≤ 1)).trans (by norm_num))
  have q : 0 ≤ 1-x*z+y*(2+x+z) := by positivity
  linarith [mul_nonneg (sub_nonneg.mpr xz) q]

theorem unit_left (m : ℕ) (hx : 0 ≤ x) (hy : y ≤ 1) (xz : x ≤ z) (zy : z ≤ y) :
    F m x y / (1+x)^m ≤ F m z y / (1+z)^m := by
  have hz := hx.trans xz
  have yn := hz.trans zy
  have q : (y-z)/(1+z) ≤ (y-x)/(1+x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg yn (sub_nonneg.mpr xz)]
  simp only [F,abs_of_nonpos (sub_nonpos.mpr (xz.trans zy)),abs_of_nonpos (sub_nonpos.mpr zy),
    neg_sub]
  rw [sub_div,sub_div _ _ ((1+z)^m)]
  simp only [← div_pow]
  exact sub_le_sub (pow_le_pow_left₀ (by positivity) (ratio_add hx hy xz) m)
    (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr zy) (by positivity)) q m)

theorem normalized_step (m : ℕ) (hx : 0 ≤ x) (yx : y ≤ x) :
    F (m+3) x y / (1+x)^(m+3) =
      (x+y)/(1+x) * (F (m+2) x y / (1+x)^(m+2)) +
        2*y * ((x-y)/(1+x)^2) * ((x-y)/(1+x))^(m+1) := by
  unfold F
  simp only [abs_of_nonneg (sub_nonneg.mpr yx),div_pow,pow_add]
  field_simp
  ring

theorem unit_right (m : ℕ) (hy : 0 ≤ y) (yx : y ≤ x) (xz : x ≤ z) (hz : z ≤ 1) :
    F (m+2) x y / (1+x)^(m+2) ≤ F (m+2) z y / (1+z)^(m+2) := by
  have hx := hy.trans yx
  have zp := hx.trans xz
  have yz := yx.trans xz
  have yp := yz.trans hz
  induction m with
  | zero =>
    have e := ratio_sq hx (le_refl 0) xz hz
    rw [sub_zero,sub_zero] at e
    have eq (u : ℝ) : F 2 u y / (1+u)^2 = 4*y * (u/(1+u)^2) := by
      rw [F,sq_abs]
      ring
    rw [eq,eq]
    exact mul_le_mul_of_nonneg_left e (by positivity)
  | succ m ih =>
    rw [normalized_step m hx yx,normalized_step m zp yz]
    refine add_le_add (mul_le_mul (ratio_add hx yp xz) ih
      (div_nonneg (Fnn _ hx hy) (by positivity)) (by positivity)) ?_
    have a := div_nonneg (sub_nonneg.mpr yx) (show 0 ≤ 1+x by positivity)
    have b := div_nonneg (sub_nonneg.mpr yz) (show 0 ≤ (1+z)^2 by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ratio_sq hx hy xz hz) (by positivity))
      (pow_le_pow_left₀ a (ratio_sub hx hy xz) _) (pow_nonneg a _)
      (mul_nonneg (by positivity) b)

end KB

theorem K_inc_one {d : ℕ} (hd : 3 ≤ d) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    MonotoneOn (fun x => K d x y / (1+x)^(d-1)) (Set.Icc 0 1) := by
  intro x hx z hz xz
  have e : d-1=d-3+2 := by omega
  simp only [K,e]
  rw [div_right_comm,div_right_comm _ _ ((1+z)^(d-3+2))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases le_total z y with p|p
  · exact KB.unit_left _ hx.1 hy.2 xz p
  rcases le_total y x with q|q
  · exact KB.unit_right _ hy.1 q xz hz.2
  exact (KB.unit_left _ hx.1 hy.2 q le_rfl).trans (KB.unit_right _ hy.1 le_rfl p hz.2)

end
end Peak
