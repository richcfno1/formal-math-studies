import Operator

namespace Ledin
noncomputable section
open Finset Polynomial
variable {m n j r : ℕ} {p q : ℚ[X]}

def Appell (T : ℕ → ℚ[X]) : Prop :=
  T 0=1 ∧ ∀ m, derivative (T (m+1))=((m:ℚ)+1) • T m

def numbers (T : ℕ → ℚ[X]) (m : ℕ) := (-1:ℚ)^m * (T m).eval 0

def ledin (M : ℕ → ℚ) (m n : ℕ) : ℚ :=
  ∑ j ∈ range (m+1),(-1:ℚ)^j * m.choose j * M j * (n:ℚ)^(m-j)

theorem identity (m j : ℕ) :
    ((m+1).choose (j+1):ℚ)*((j:ℚ)+1)=(m.choose j:ℚ)*((m:ℚ)+1) := by
  exact_mod_cast (Nat.choose_succ_right_eq (m+1) j).trans (Nat.choose_mul_succ_eq m j).symm

variable {T : ℕ → ℚ[X]}

theorem coefficients (e : Appell T) (m j : ℕ) :
    (T m).coeff j=(m.choose j:ℚ)*(T (m-j)).eval 0 := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp [coeff_zero_eq_eval_zero]
    | succ j => rw [e.1,coeff_one,Nat.choose_eq_zero_of_lt (show 0<j+1 by omega)];simp
  | succ m ih =>
    cases j with
    | zero => simp [coeff_zero_eq_eval_zero]
    | succ j =>
      have h := congrArg (fun f : ℚ[X] => f.coeff j) (e.2 m)
      change (derivative _).coeff _=(_ • T m).coeff _ at h
      rw [coeff_derivative,smul_eq_C_mul,coeff_C_mul,ih] at h
      rw [Nat.succ_sub_succ_eq_sub]
      apply mul_right_cancel₀ (show (j:ℚ)+1≠0 by positivity)
      linarith [congrArg (fun x => x*(T (m-j)).eval 0) (identity m j)]

theorem degree (e : Appell T) (m : ℕ) : (T m).natDegree=m := by
  have t : (T m).natDegree≤m := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j h
    rw [coefficients e,Nat.choose_eq_zero_of_lt h]
    simp
  have u : (T m).coeff m=1 := by simp [coefficients e,e.1]
  exact t.antisymm (le_natDegree_of_ne_zero (by rw [u];norm_num))

theorem sign_cancel (T : ℕ → ℚ[X]) (m : ℕ) :
    (-1:ℚ)^m * numbers T m = (T m).eval 0 := by
  rw [numbers,←mul_assoc,←mul_pow]
  norm_num

theorem expansion (e : Appell T) (m n : ℕ) : ledin (numbers T) m n=(T m).eval (n:ℚ) := by
  rw [ledin,←sum_range_reflect]
  conv => rhs;rw [as_sum_range_C_mul_X_pow (T m),degree e,eval_finsetSum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show m+1-1-i=m-i by omega,show m-(m-i)=i by omega,
      Nat.choose_symm (by omega : i≤m),eval_mul,eval_C,eval_pow,eval_X,coefficients e]
  rw [mul_right_comm ((-1:ℚ)^(m-i)),sign_cancel]
  ring

theorem appU : Appell U := ⟨u_zero,u_deriv⟩
theorem appV : Appell V := ⟨v_zero,v_deriv⟩

end
end Ledin
