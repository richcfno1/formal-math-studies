import Lagrange

noncomputable section
namespace Barry
open PowerSeries

def cat : Series := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

theorem cat_coeff (n : ℕ) : coeff n cat = (catalan n:ℚ) := by
  rw [cat,coeff_map,catalanSeries_coeff];rfl

theorem cat_eq : cat = 1+X*cat^2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  rw [map_add,map_mul,map_one,map_pow,map_X,mul_comm,add_comm] at h
  exact h.symm

theorem cat_cc : constantCoeff cat = 1 := by rw [cat_eq];simp

theorem cat_nz : constantCoeff cat ≠ 0 := by rw [cat_cc];exact one_ne_zero

def V : Series := ((1+X)⁻¹)^2

theorem V_cc : constantCoeff V = 1 := by simp [V]

theorem V_nz : constantCoeff V ≠ 0 := by rw [V_cc];exact one_ne_zero

theorem one_X_nz : constantCoeff (1+X:Series) ≠ 0 := by simp

theorem V_derivative : d⁄dX V = -(2 * V * (1+X)⁻¹) := by
  rw [V,derivative_pow,derivative_inv',map_add,derivative_one,derivative_X]
  norm_num
  ring

theorem V_jac : jac V * (1+X) = 1-X := by
  have hd : (d⁄dX (X*V)) * (1+X) = V*(1-X) := by
    rw [derivative_XU,V_derivative]
    linear_combination -2 * X * V * (PowerSeries.inv_mul_cancel (1+X) one_X_nz)
  rw [jac,mul_assoc,hd,← mul_assoc,PowerSeries.inv_mul_cancel _ V_nz,one_mul]

theorem cat_inv_cc : constantCoeff (cat-1) = 0 := by simp [cat_cc]

theorem V_ev : V ⟪⟫ (cat-1) = (cat⁻¹)^2 := by
  rw [V,ev_pow cat_inv_cc,ev_inv cat_inv_cc one_X_nz,ev_add cat_inv_cc,
    ev_one cat_inv_cc,ev_X cat_inv_cc,add_sub_cancel]

theorem cat_inverse : Inverse V (cat-1) := by
  apply mk_inverse V_nz cat_inv_cc
  have hc : cat-1 = X*cat^2 := by linear_combination cat_eq
  rw [ev_mul cat_inv_cc,ev_X cat_inv_cc,V_ev,hc,mul_assoc,← mul_pow,
    PowerSeries.mul_inv_cancel _ cat_nz,one_pow,mul_one]

/-- Entry of the ordinary Riordan array (cat, X cat^(m-2)).
Multiplication by the square of the inverse also handles m = 0, 1. -/
def riordanEntry (m i j : ℕ) : ℚ :=
  coeff i (cat * (X * (cat^m * (cat⁻¹)^2))^j)

def g (m : ℕ) : Series := mk (fun n => riordanEntry m (2*n) n)

theorem central_entry (m n : ℕ) :
    coeff n (g m) = coeff n (((cat⁻¹)^2)^n * (cat*cat^(m*n))) := by
  rw [g,coeff_mk,riordanEntry,two_mul,mul_pow,mul_left_comm,coeff_X_pow_mul,
    mul_pow,← pow_mul];ring_nf

theorem catalan_diagonal (m n : ℕ) :
    coeff n (g m) = coeff n ((1-X)*(1+X)^(m*n):Series) := by
  have hd := cat_inverse.diagonal ((1+X)*(1+X)^(m*n)) n
  rw [V_ev,ev_mul cat_inv_cc,ev_pow cat_inv_cc,ev_add cat_inv_cc,
    ev_one cat_inv_cc,ev_X cat_inv_cc,add_sub_cancel,← mul_assoc (jac V),V_jac] at hd
  rw [central_entry,hd]

end Barry
