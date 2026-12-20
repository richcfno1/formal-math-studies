import ValleyCut
import KBasic

open MeasureTheory Filter
namespace Peak
open scoped Classical
noncomputable section

/-- An increasing path with n internal coordinates. -/
def rising (n : ℕ) (x y : ℝ) : ℝ :=
  if x < y then (y-x)^n / n.factorial else 0

theorem rising_int (n : ℕ) (a b y : ℝ) :
    IntervalIntegrable (fun x => rising n x y) volume a b := by
  have h : (fun x => rising n x y) =
      (Set.Iio y).indicator (fun x => (y-x)^n/(n.factorial:ℝ)) := by
    ext x; simp [Set.indicator,rising]
  rw [h,intervalIntegrable_iff]
  exact ((Continuous.integrableOn_Icc (by fun_prop :
    Continuous fun x => (y-x)^n/(n.factorial:ℝ))).mono_set Set.Ioc_subset_Icc_self).indicator
      measurableSet_Iio

theorem rising_right (n : ℕ) {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (∫ z in x..1, rising n z y) = rising (n+1) x y := by
  by_cases h : x < y
  · unfold rising
    rw [ite_eq_left h, cut_right _ hx h.le, min_eq_right hy, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun z : ℝ => z^n),integral_pow,sub_self,
      zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ]
    push_cast
    have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    field_simp
  rw [rising,ite_eq_right h,← intervalIntegral.integral_zero (a := x) (b := 1)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hx]
  intro z hz
  exact ite_eq_right (not_lt.mpr ((le_of_not_gt h).trans hz.1))

theorem rising_piece (n : ℕ) {x y : ℝ} (h : x < y) :
    K (n+1) x y + rising n x y =
      ((x+y)^n + (y-x)^n)/(2*(n.factorial:ℝ)) := by
  rw [K,Nat.add_sub_cancel,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h.le),
    rising,ite_eq_left h]
  ring

theorem falling_piece (n : ℕ) {x y : ℝ} (h : y ≤ x) :
    K (n+1) x y + rising n x y =
      ((x+y)^n - (x-y)^n)/(2*(n.factorial:ℝ)) := by
  rw [K,Nat.add_sub_cancel,abs_of_nonneg (sub_nonneg.mpr h),
    rising,ite_eq_right (not_lt.mpr h),add_zero]

theorem next_left (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    (∫ z in (0:ℝ)..x, K (n+1) z y + rising n z y) = K (n+2) x y := by
  have he : (∫ z in (0:ℝ)..x, K (n+1) z y + rising n z y) =
      ∫ z in (0:ℝ)..x, ((z+y)^n+(y-z)^n)/(2*(n.factorial:ℝ)) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [Set.uIoo_of_le hx]
    exact fun z hz => rising_piece n (hz.2.trans_le h)
  rw [he, intervalIntegral.integral_div,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_comp_add_right (fun z : ℝ => z^n),
    intervalIntegral.integral_comp_sub_left (fun z : ℝ => z^n),
    integral_pow, integral_pow, zero_add, sub_zero,K,
    show n+2-1 = n+1 by omega,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),Nat.factorial_succ]
  push_cast
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  field_simp
  ring

theorem next_right (n : ℕ) {x y : ℝ} (h : y ≤ x) :
    (∫ z in y..x, K (n+1) z y + rising n z y) = K (n+2) x y - K (n+2) y y := by
  have he : (∫ z in y..x, K (n+1) z y + rising n z y) =
      ∫ z in y..x, ((z+y)^n-(z-y)^n)/(2*(n.factorial:ℝ)) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le h]
    exact fun z hz => falling_piece n hz.1
  rw [he, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_comp_add_right (fun z : ℝ => z^n),
    intervalIntegral.integral_comp_sub_right (fun z : ℝ => z^n),
    integral_pow, integral_pow, sub_self,K,K,
    show n+2-1 = n+1 by omega,abs_of_nonneg (sub_nonneg.mpr h),sub_self,abs_zero,
    Nat.factorial_succ]
  push_cast
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  field_simp
  ring

theorem kernel_rec (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ z in (0:ℝ)..x, K (n+1) z y + rising n z y) = K (n+2) x y := by
  rcases le_total x y with h|h
  · exact next_left n hx h
  have hi (a b : ℝ) : IntervalIntegrable
      (fun z => K (n+1) z y + rising n z y) volume a b := by
    exact ((Continuous.intervalIntegrable (by unfold K; fun_prop :
      Continuous fun z => K (n+1) z y) _ _)).add (rising_int ..)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 y) (hi y x),
    next_left n hy le_rfl, next_right n h]
  ring

end
end Peak
