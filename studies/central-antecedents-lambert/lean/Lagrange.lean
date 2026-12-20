import Residue

noncomputable section
namespace Barry
open PowerSeries

variable {U T : Series}

theorem linear_unit (h : constantCoeff U ≠ 0) : IsUnit (coeff 1 (X*U)) := by
  rw [show 1=0+1 by rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
  exact isUnit_iff_ne_zero.mpr h

def rev (U : Series) (h : constantCoeff U ≠ 0) : Series :=
  (X*U).substInvOfIsUnit (linear_unit h)

structure Inverse (U T : Series) : Prop where
  nz : constantCoeff U ≠ 0
  zero : constantCoeff T = 0
  forward : T ⟪⟫ (X*U) = X
  backward : (X*U) ⟪⟫ T = X

theorem rev_inverse (h : constantCoeff U ≠ 0) : Inverse U (rev U h) :=
  ⟨h,constantCoeff_substInvOfIsUnit _ _,
    subst_substInvOfIsUnit_left _ (cc_XU _) _,subst_substInvOfIsUnit_right _ (cc_XU _) _⟩

theorem eq_rev (h : constantCoeff U ≠ 0) (ht : constantCoeff T = 0)
    (hb : (X*U) ⟪⟫ T = X) : T = rev U h :=
  eq_substInvOfIsUnit_of_subst_eq_X _ (cc_XU _) _ (has ht) hb

theorem mk_inverse (h : constantCoeff U ≠ 0) (ht : constantCoeff T = 0)
    (hb : (X*U) ⟪⟫ T = X) : Inverse U T := by
  rw [eq_rev h ht hb]
  exact rev_inverse h

theorem chain (h : constantCoeff T = 0) (F : Series) :
    d⁄dX (F ⟪⟫ T) = (d⁄dX F) ⟪⟫ T * d⁄dX T := derivative_subst (has h)

def jac (U : Series) : Series := U⁻¹ * d⁄dX (X*U)

theorem Inverse.diagonal (h : Inverse U T) (F : Series) (n : ℕ) :
    coeff n ((U ⟪⟫ T)^n * (F ⟪⟫ T)) = coeff n (jac U * F) := by
  rw [change_of_variable h.nz _ n,ev_mul (cc_XU _),ev_pow (cc_XU _),
    ev_comp h.zero (cc_XU _),ev_comp h.zero (cc_XU _),h.forward,ev_id,ev_id]
  congr 1
  calc
    _ = (U⁻¹ * U)^n * (jac U * F) := by rw [mul_pow,pow_succ,jac];ring
    _ = _ := by rw [PowerSeries.inv_mul_cancel _ h.nz,one_pow,one_mul]

theorem Inverse.lagrange (h : Inverse U T) (F : Series) (n : ℕ) :
    coeff (n+1) (F ⟪⟫ T) * (↑n+1) = coeff n ((U⁻¹)^(n+1) * d⁄dX F) := by
  have e := chain (cc_XU U) (F ⟪⟫ T)
  rw [ev_comp h.zero (cc_XU U),h.forward,ev_id] at e
  rw [← coeff_derivative,change_of_variable h.nz _ n,mul_assoc,mul_comm (d⁄dX _),← e]

end Barry
