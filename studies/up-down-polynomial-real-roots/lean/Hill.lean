import Right

noncomputable section
namespace Up
open Polynomial Finset

variable {r d i : ℕ} {x y z : ℝ}
open Real

def hill (r d : ℕ) (x : ℝ) := x * ∏ i ∈ range d, (r+1+(i : ℝ)-x)
def slope (r d : ℕ) (x : ℝ) := x⁻¹ - ∑ i ∈ range d, (r+1+(i : ℝ)-x)⁻¹

theorem left_value (r d : ℕ) (x : ℝ) : value r d x = (-1 : ℝ)^d * hill r d x := by
  simp only [value,hill,show ∀ i : ℕ, x - (r+1+(i:ℝ)) = -(r+1+(i:ℝ)-x) from fun i => by ring,
    prod_neg,card_range]
  ring

theorem step (r d : ℕ) (x : ℝ) :
    hill r (d+1) x = hill r d x * (r+1+(d:ℝ)-x) := by
  simp [hill,prod_range_succ,mul_assoc]

theorem continuous_hill (r d : ℕ) : Continuous (hill r d) := by
  unfold hill
  fun_prop

theorem factor (h : x < r+(1 : ℝ)) (i : ℕ) : 0 < r+1+(i : ℝ)-x := by
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem positive (h : x < r+(1 : ℝ)) (g : 0 < x) (d : ℕ) : 0 < hill r d x :=
  mul_pos g (prod_pos (fun i _ => factor h i))

theorem log_hill (h : x < r+(1 : ℝ)) (g : 0 < x) (d : ℕ) :
    log (hill r d x) = log x + ∑ i ∈ range d, log (r+1+(i : ℝ)-x) := by
  rw [hill,log_mul g.ne' (prod_pos (fun i _ => factor h i)).ne',
    log_prod (fun i _ => (factor h i).ne')]

theorem log_linear (a b : ℝ) (p : 0 < a) (q : 0 < b) :
    log a - log b ≤ (a-b) * b⁻¹ := by
  rw [← log_div p.ne' q.ne']
  apply le_trans (log_le_sub_one_of_pos (div_pos p q))
  field_simp
  exact le_rfl

theorem tangent (d : ℕ) (px : 0 < x) (hx : x < r+(1 : ℝ))
    (py : 0 < y) (hy : y < r+(1 : ℝ)) (xy : x ≠ y) :
    log (hill r d x) - log (hill r d y) < (x-y) * slope r d y := by
  rw [log_hill hx px,log_hill hy py,slope]
  have u : log x - log y < (x-y) * y⁻¹ := by
    rw [← log_div px.ne' py.ne']
    apply lt_of_lt_of_le (log_lt_sub_one_of_pos (div_pos px py)
      (mt (div_eq_one_iff_eq py.ne').mp xy))
    field_simp
    exact le_rfl
  have v : (∑ i ∈ range d, log (r+1+(i : ℝ)-x)) - (∑ i ∈ range d, log (r+1+(i : ℝ)-y)) ≤
      (y-x) * ∑ i ∈ range d, (r+1+(i : ℝ)-y)⁻¹ := by
    rw [← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    have t := log_linear _ _ (factor hx i) (factor hy i)
    rwa [show r+1+(i:ℝ)-x-(r+1+(i:ℝ)-y)=y-x by ring] at t
  linarith

theorem no_three (a : 0 < x) (b : x < y) (c : y < z) (e : z < r+(1 : ℝ))
    (l : hill r d x = hill r d y) (h : hill r d z = hill r d y) : False := by
  have u := tangent d a (b.trans (c.trans e)) (a.trans b) (c.trans e) b.ne
  have v := tangent d ((a.trans b).trans c) e (a.trans b) (c.trans e) c.ne'
  rw [l,sub_self] at u
  rw [h,sub_self] at v
  by_cases t : 0 ≤ slope r d y
  · exact not_le_of_gt u (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b.le) t)
  exact not_le_of_gt v (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr c.le) (le_of_not_ge t))
end Up
