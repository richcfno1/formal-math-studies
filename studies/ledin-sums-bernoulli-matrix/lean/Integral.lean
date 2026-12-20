import Matrix

namespace Ledin
noncomputable section
open Finset Polynomial
variable {m n j r : ℕ} {p q : ℚ[X]}

def delta (m j : ℕ) : ℤ := (1-(-1:ℤ)^(m-j))*m.choose j

theorem powers_action (m : ℕ) :
    D (X^m) = X^m+∑ j ∈ range m,(delta m j:ℚ) • X^j := by
  have h : (D (X^m)).natDegree≤m := by
    rw [apply_D]
    apply le_trans (natDegree_sub_le _ _) (max_le _ _)
    · apply natDegree_add_le_of_degree_le <;> simp
    rw [natDegree_taylor,natDegree_X_pow]
  conv => lhs; rw [as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le h),sum_range_succ,add_comm]
  have t := leading (X^m)
  rw [natDegree_X_pow,leadingCoeff_X_pow] at t
  rw [t,map_one,one_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [apply_D,coeff_sub,coeff_add,taylor_X_pow,taylor_X_pow,coeff_X_add_C_pow,coeff_X_add_C_pow,
    coeff_X_pow,ite_eq_right hj.ne,smul_eq_C_mul]
  congr 2
  unfold delta
  push_cast
  ring

theorem integer_rec (m : ℕ) : V m=X^m-∑ j ∈ range m,(delta m j:ℚ) • V j := by
  have e := congrArg inverse (powers_action m)
  rw [left_inv,map_add,map_sum] at e
  simp only [map_smul] at e
  exact eq_sub_of_add_eq e.symm

def Integral (r : ℚ) := ∃ t : ℤ, r=t

theorem value_integral (m : ℕ) (x : ℤ) : Integral ((V m).eval (x:ℚ)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    unfold Integral at ih
    choose! z hz using ih
    refine ⟨x^m - ∑ j ∈ range m,delta m j*z j,?_⟩
    conv => lhs;rw [integer_rec m,eval_sub,eval_pow,eval_X,eval_finsetSum]
    push_cast
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [eval_smul,smul_eq_mul,hz j (mem_range.mp hj)]

theorem integer_inverse (n : ℕ) (i j : Fin n) : Integral ((table n)⁻¹ i j) := by
  rw [matrix_inverse]
  change Integral ((I i.val).coeff j.val)
  generalize i.val=m
  generalize j.val=l
  cases l with
  | zero =>
    rw [I_zero]
    simpa using value_integral m 0
  | succ r =>
    rw [I_next,coefficients appU,U,taylor_eval,zero_add]
    obtain ⟨z,h⟩ := value_integral (m-r) 1
    rw [Int.cast_one] at h
    refine ⟨(if r=m then 1 else 0)-(m.choose r:ℤ)*z,?_⟩
    rw [h]
    split <;> push_cast <;> rfl

end
end Ledin
