import Claims

namespace Ledin
noncomputable section
open Finset Polynomial
variable {m n j r : ℕ} {p q : ℚ[X]}

def B : ℕ → ℕ → ℚ
  | 0, j => if j=0 then 1 else 0
  | m+1, j => b m j

def reconstruct : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun p := C (p.eval 0) + X*(p-taylor (-1) p)
  map_add' p q := by rw [eval_add,map_add,map_add];ring
  map_smul' c p := by
    simp only [RingHom.id_apply,eval_smul,smul_eq_mul,map_mul,map_smul]
    simp only [smul_eq_C_mul]
    ring

def I (m : ℕ) := reconstruct (V m)

theorem I_formula (m : ℕ) : I m=C ((V m).eval 0) + X*(X^m-U m) := by
  have e := right_inv (X^m)
  change D (V m)=_ at e
  rw [apply_D] at e
  change C ((V m).eval 0) + X*(V m-taylor (-1) (V m))=_
  conv => rhs;rw [←e,U]
  ring

theorem I_zero (m : ℕ) : (I m).coeff 0=(V m).eval 0 := by
  rw [I_formula,coeff_add,coeff_X_mul_zero,coeff_C_zero,add_zero]

theorem I_next (m j : ℕ) :
    (I m).coeff (j+1) = (if j=m then 1 else 0) - (U m).coeff j := by
  rw [I_formula,coeff_add,coeff_X_mul,coeff_C,coeff_sub,coeff_X_pow]
  simp

theorem I_col (h : j<m) :
    (I m).coeff (j+1) = -((m.choose j:ℚ)*(-1:ℚ)^(m-j)*numbers U (m-j)) := by
  rw [I_next,ite_eq_right h.ne,zero_sub,coefficients appU,mul_assoc,sign_cancel]

theorem I_row (m : ℕ) : (I m).eval 1=(U m).eval 0 := by
  have t := congrArg (eval 1) (show D (V m)=X^m from right_inv _)
  rw [apply_D,eval_sub,eval_add,taylor_eval,taylor_eval,eval_pow,eval_X,one_pow,
    add_neg_cancel] at t
  rw [I_formula,eval_add,eval_C,eval_mul,eval_X,eval_sub,eval_pow,eval_X,one_pow,U,
    taylor_eval,taylor_eval,zero_add]
  linarith

theorem bary (m : ℕ) :
    (∑ j ∈ range (m+1),B m j • I j)=X^m := by
  cases m with
  | zero =>
    simp [B,I_formula,v_zero,u_zero]
  | succ m =>
    have t : (∑ j ∈ range (m+1+1),B (m+1) j • V j) = P m := by
      rw [sum_range_succ]
      simp only [B,b_top]
      exact (lin m).symm
    rw [show (∑ j ∈ range (m+1+1),B (m+1) j • I j)=reconstruct (P m) by
      rw [←t,map_sum];simp only [map_smul,I]]
    change C ((P m).eval 0)+X*(P m-taylor (-1) (P m)) = _
    rw [eval_zero_P,map_zero,zero_add,difference,pow_succ']

end
end Ledin
