import Difference

noncomputable section
namespace Leaf
open Polynomial Finset

theorem first_step (k : ℕ) :
    (numerator (k+1)).coeff 1 = (numerator k).coeff 1 + (T k).coeff 1 := by
  apply mul_left_cancel₀ (show (2:ℤ)^(k+1) ≠ 0 by positivity)
  rw [← scaled_coeff,sum_double]
  simp_rw [Q_first,Q_odd,T_first]
  rw [sum_add_distrib,← mul_sum,scaled_coeff,sum_const,sum_const,card_range]
  rw [nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem num_initial : numerator 0 = 1 := by
  simpa [Q] using (average 0).symm

theorem first (k : ℕ) :
    (numerator (k+1)).coeff 1 = 1 + (T (k+1)).coeff 1 := by
  induction k with
  | zero =>
    rw [first_step,T_first,num_initial,T_zero]
    simp [coeff_one]
  | succ k ih =>
    have e : 1 ≠ 2^(k+1) := ne_of_lt (Nat.one_lt_pow (by omega) (by decide))
    rw [first_step,ih,T_first (k+1),ite_eq_right e]
    ring

theorem top (k : ℕ) : (numerator (k+1)).coeff (span (k+1)) = 0 := by
  have u := congrArg (fun f : ℤ[X] => f.coeff 0) (corrected k)
  simp only [coeff_sub,num_unit,T_unit,coeff_reflect,revAt_zero] at u
  omega

theorem next (k : ℕ) : (numerator (k+1)).coeff (span (k+1) - 1) = 1 := by
  have u := congrArg (fun f : ℤ[X] => f.coeff 1) (corrected k)
  simp only [coeff_sub,first,coeff_reflect,revAt_le (span_pos (show 1 ≤ k+1 by omega))] at u
  linarith

theorem exact_degree (k : ℕ) : (numerator (k+1)).natDegree + 1 = span (k+1) := by
  have p := span_pos (show 1 ≤ k+1 by omega)
  have b : (numerator (k+1)).natDegree ≤ span (k+1)-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j h
    by_cases e : j = span (k+1)
    · exact e.symm ▸ top k
    exact natDegree_le_iff_coeff_eq_zero.mp (span_bound (k+1)) j (by omega)
  have e := natDegree_eq_of_le_of_coeff_ne_zero b (by rw [next]; decide)
  omega

/-- Append a zero at the high end of the coefficients, then subtract the reverse. -/
def defect (p : ℤ[X]) := p - reflect (p.natDegree+1) p

theorem defect_coeff (p : ℤ[X]) (i : ℕ) (h : i ≤ p.natDegree+1) :
    (defect p).coeff i = p.coeff i - p.coeff (p.natDegree+1-i) := by
  rw [defect,coeff_sub,coeff_reflect,revAt_le h]

theorem corrected_defect (k : ℕ) : defect (numerator (k+1)) = T (k+1) := by
  rw [defect,exact_degree,corrected]
end Leaf
