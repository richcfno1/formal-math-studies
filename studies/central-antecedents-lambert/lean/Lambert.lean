import Lagrange

noncomputable section
namespace Barry
open PowerSeries

theorem exp_nz : constantCoeff (exp ℚ) ≠ 0 := by simp

def W : Series := rev (exp ℚ) exp_nz

theorem W_inverse : Inverse (exp ℚ) W := rev_inverse exp_nz

theorem W_equation : W * ((exp ℚ) ⟪⟫ W) = X := by
  have h := W_inverse.backward
  rw [ev_mul W_inverse.zero,ev_X W_inverse.zero] at h
  exact h

theorem W_unique {F : Series} (h : constantCoeff F = 0)
    (he : F * ((exp ℚ) ⟪⟫ F) = X) : F = W :=
  eq_rev exp_nz h (by rw [ev_mul h,ev_X h,he])

def J : Series := (exp ℚ) ⟪⟫ (-X)

theorem negX_cc : constantCoeff (-(X:Series)) = 0 := by simp

theorem J_cc : constantCoeff J = 1 := by rw [J,ev_cc negX_cc,constantCoeff_exp]

theorem J_nz : constantCoeff J ≠ 0 := by rw [J_cc];exact one_ne_zero

theorem J_derivative : d⁄dX J = -J := by
  rw [J,chain negX_cc,derivative_exp,map_neg,derivative_X,mul_neg,mul_one]

theorem J_jac : jac J = 1 - X := by
  rw [jac,derivative_XU,J_derivative,mul_add,PowerSeries.inv_mul_cancel _ J_nz,
    mul_left_comm J⁻¹,mul_neg,PowerSeries.inv_mul_cancel _ J_nz];ring

def tree : Series := rev J J_nz

theorem tree_inverse : Inverse J tree := rev_inverse J_nz

theorem W_neg : W ⟪⟫ (-X) = -tree := by
  have h : constantCoeff (-(W ⟪⟫ (-X))) = 0 := by
    rw [map_neg,ev_cc negX_cc,W_inverse.zero,neg_zero]
  have hw := congrArg (fun F => F ⟪⟫ (-X)) W_equation
  rw [ev_mul negX_cc,ev_comp W_inverse.zero negX_cc,ev_X negX_cc] at hw
  apply neg_eq_iff_eq_neg.mp
  apply eq_rev J_nz h
  rw [ev_mul h,ev_X h,J,ev_comp negX_cc h,ev_neg h,ev_X h,neg_neg,neg_mul,hw,neg_neg]

theorem W_neg_ne : W ⟪⟫ (-X) ≠ 0 := by
  rw [W_neg,neg_ne_zero]
  have ht := tree_inverse.backward
  rw [ev_mul tree_inverse.zero,ev_X tree_inverse.zero] at ht
  intro h
  rw [h,zero_mul] at ht
  exact X_ne_zero ht.symm

/-- Exact division in the power series domain. Only used when a quotient exists. -/
def divide (A B : Series) : Series := by
  classical
  exact if h : ∃ Q, B*Q=A then h.choose else 0

theorem divide_eq {A B Q : Series} (h : B ≠ 0) (e : B*Q=A) : divide A B = Q := by
  have hq : ∃ Q, B*Q=A := ⟨Q,e⟩
  unfold divide
  rw [dite_eq_left hq]
  exact mul_left_cancel₀ h (hq.choose_spec.trans e.symm)

def antecedent (m : ℕ) : Series :=
  divide (-X * (1-W ⟪⟫ (-X))^m) (W ⟪⟫ (-X))

theorem quotient_witness (m : ℕ) :
    W ⟪⟫ (-X) * ((J ⟪⟫ tree)*(1+tree)^m) = -X * (1-W ⟪⟫ (-X))^m := by
  have ht := tree_inverse.backward
  rw [ev_mul tree_inverse.zero,ev_X tree_inverse.zero] at ht
  rw [W_neg,sub_neg_eq_add,← mul_assoc,neg_mul,ht]

theorem antecedent_eq (m : ℕ) :
    antecedent m = (J ⟪⟫ tree)*(1+tree)^m :=
  divide_eq W_neg_ne (quotient_witness m)

theorem antecedent_cc (m : ℕ) : constantCoeff (antecedent m) = 1 := by
  rw [antecedent_eq,map_mul,ev_cc tree_inverse.zero,J_cc]
  simp [tree_inverse.zero]

theorem lambert_diagonal (m n : ℕ) :
    coeff n ((antecedent m)^n) = coeff n ((1-X)*(1+X)^(m*n):Series) := by
  have hd := tree_inverse.diagonal ((1+X)^(m*n)) n
  rw [ev_pow tree_inverse.zero,ev_add tree_inverse.zero,ev_one tree_inverse.zero,
    ev_X tree_inverse.zero,J_jac] at hd
  rw [antecedent_eq,mul_pow,← pow_mul,hd]

end Barry
