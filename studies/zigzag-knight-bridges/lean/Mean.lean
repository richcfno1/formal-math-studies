import Expansion

open Finset
namespace Zigzag
noncomputable section

def J : Fn := fun x _ _ => 1/L x
def dJ : Fn := fun x y _ => -slope x (4*y) * (1/L (x+4*y)) * (1/L x)
def R : Fn := T (fun _ _ _ => 0) J dJ
def alpha := (q+1)/2
def beta := q - 3/10

theorem J_shift (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    J (x+4*y) y z = J x y z + 4*y*dJ x y z :=
  L_recip hx (by positivity)

theorem test_J : Test J := test_inv

theorem test_dJ : Test dJ :=
  ((test_neg (test_slope Test.x ((Test.const 4).mul Test.y))).mul
    (test_shift test_inv)).mul test_inv

theorem test_R : Test R := test_T (Test.const _) test_J test_dJ

theorem R_at (z : ℝ) : R q 0 z = 2*beta := by
  unfold R T J dJ beta
  simp only [mul_zero,add_zero,slope_at,L_at,up,G,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true]
  have h := q_pos.ne'
  field_simp
  ring_nf
  rw [show q^3 = q^2*q by ring,show q^4 = q^2*q^2 by ring,q_sq]
  ring

theorem first_exact {n : ℕ} (hn : 5 ≤ n) :
    E n (fun x _ _ => x) = q + t n * E n R := by
  refine transport (f := fun x _ _ => x) ?_ J_shift hn
  intro x y z hx _
  unfold J
  have h := (L_pos hx).ne'
  simp [h]

theorem expected_normalized {n : ℕ} (hn : 5 ≤ n) :
    E n (fun x _ _ => x) = (2 * expectedSteps n - n)/n := by
  unfold E avg expectedSteps avg s
  simp_rw [← mul_div_assoc,mul_sub, mul_left_comm (W n _) (2:ℝ)]
  simp only [div_eq_mul_inv]
  rw [← sum_mul,sum_sub_distrib,← mul_sum,← sum_mul]
  change ((2 * _ - mass n * (n:ℝ)) * (n:ℝ)⁻¹) * (mass n)⁻¹ = _
  have h0 := (mass_pos hn).ne'
  have h1 : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem expected_exact {n : ℕ} (hn : 5 ≤ n) :
    expectedSteps n = alpha*n + E n R/2 := by
  have h := first_exact hn
  rw [expected_normalized hn,t] at h
  have h0 : (n:ℝ) ≠ 0 := by positivity
  field_simp at h
  unfold alpha
  linarith

theorem mean_correction :
    ∃ c : ℝ, ∀ n : ℕ, 5 ≤ n → |expectedSteps n - (alpha*n + beta)| ≤ c / n := by
  obtain ⟨c,h⟩ := E_first test_R
  refine ⟨c/2,fun n hn => ?_⟩
  have hh := h n hn
  rw [R_at,t,abs_le] at hh
  rw [expected_exact hn,abs_le]
  simp only [div_eq_mul_inv] at hh ⊢
  constructor <;> linarith

end
end Zigzag
