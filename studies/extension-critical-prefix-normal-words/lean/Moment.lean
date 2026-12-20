import Pivot

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

def W (μ : Fin n → ℝ) (w : Word n) := ∏ i, (1 + μ i * sign (w i))
def Z (θ : Fin n → ℝ) (w : Word n) := ∑ i, θ i * sign (w i)

theorem W_nonneg {μ : Fin n → ℝ} (h : ∀ i, |μ i| ≤ 1) (w : Word n) : 0 ≤ W μ w := by
  apply prod_nonneg
  intro i _
  have := abs_le.mp (h i)
  cases e : w i <;> simp [sign] <;> linarith

theorem W_sum (μ : Fin n → ℝ) : avg (W μ) = 1 := by
  unfold W
  rw [avg_product (fun i b => 1 + μ i * sign b)]
  exact prod_eq_one fun i _ => by simp [sign]; ring

theorem W_square (μ : Fin n → ℝ) :
    avg (fun w => W μ w ^ 2) ≤ exp (∑ i, μ i ^ 2) := by
  unfold W
  simp_rw [← prod_pow]
  rw [avg_product (fun i b => (1+μ i * sign b)^2),exp_sum]
  apply prod_le_prod₀
  · intro i _; positivity
  intro i _
  refine le_trans ?_ (add_one_le_exp _)
  simp [sign]
  exact le_of_eq (by ring)

theorem pair_moment (a t : ℝ) (ha : |a| ≤ 1) (ht : |t| ≤ 1) :
    ((1+a) * exp t + (1-a) * exp (-t))/2 ≤ exp (a*t+t^2) := by
  have e := (abs_le.mp (abs_exp_sub_one_sub_id_le ht)).2
  have g := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |-t| ≤ 1 by simpa using ht))).2
  have l := mul_le_mul_of_nonneg_left e (show 0 ≤ 1+a by linarith [abs_le.mp ha])
  have r := mul_le_mul_of_nonneg_left g (show 0 ≤ 1-a by linarith [abs_le.mp ha])
  refine le_trans ?_ (add_one_le_exp _)
  linarith

theorem moment {μ θ : Fin n → ℝ} (ha : ∀ i, |μ i| ≤ 1) (ht : ∀ i, |θ i| ≤ 1) :
    avg (fun w => W μ w * exp (Z θ w)) ≤ exp (∑ i, (μ i * θ i + θ i ^ 2)) := by
  unfold W Z
  simp_rw [exp_sum,← prod_mul_distrib]
  rw [avg_product (fun i b => (1+μ i * sign b)*exp (θ i * sign b))]
  apply prod_le_prod₀
  · intro i _
    have := abs_le.mp (ha i)
    simp [sign]
    exact div_nonneg (add_nonneg (mul_nonneg (by linarith) (exp_pos _).le)
      (mul_nonneg (by linarith) (exp_pos _).le)) (by norm_num)
  intro i _
  simpa [sign,sub_eq_add_neg] using pair_moment _ _ (ha i) (ht i)

end
end PN
