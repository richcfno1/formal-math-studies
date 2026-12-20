import Lagrange

noncomputable section
namespace Barry
open PowerSeries

def central (A : Series) : Series := mk fun n => coeff n (A^n)

theorem central_coeff (A : Series) (n : ℕ) : coeff n (central A) = coeff n (A^n) :=
  coeff_mk _ _

theorem central_cc (A : Series) : constantCoeff (central A) = 1 := by
  rw [central,constantCoeff_mk,pow_zero,coeff_zero_eq_constantCoeff_apply,map_one]

variable {A U T F G : Series}

theorem inverse_central (h : Inverse U T) : central (U ⟪⟫ T) = jac U := by
  ext n
  have hd := h.diagonal 1 n
  rw [ev_one h.zero,mul_one,mul_one] at hd
  rw [central_coeff,hd]

theorem unit_parameters (h : constantCoeff A ≠ 0) :
    ∃ U T, Inverse U T ∧ A = U ⟪⟫ T := by
  have hi : constantCoeff A⁻¹ ≠ 0 := by rw [constantCoeff_inv];exact inv_ne_zero h
  let Y := rev A⁻¹ hi
  have hy : Inverse A⁻¹ Y := rev_inverse hi
  have hu : constantCoeff (A ⟪⟫ Y) ≠ 0 := by rw [ev_cc hy.zero];exact h
  have eq : X * (A ⟪⟫ Y) = Y := by
    have e := hy.backward
    rw [ev_mul hy.zero,ev_X hy.zero,ev_inv hy.zero h] at e
    calc
      _ = Y*(A ⟪⟫ Y)⁻¹*(A ⟪⟫ Y) := by rw [e]
      _ = _ := by rw [mul_assoc,PowerSeries.inv_mul_cancel _ hu,mul_one]
  refine ⟨A ⟪⟫ Y,X*A⁻¹,⟨hu,cc_XU _,?_,?_⟩,?_⟩
  · rw [eq,hy.backward]
  · rw [eq,hy.forward]
  · rw [ev_comp hy.zero (cc_XU _),hy.forward,ev_id]

theorem unit_ode (h : constantCoeff U ≠ 0) :
    X*d⁄dX U = U*(jac U-1) := by
  rw [jac,mul_sub,← mul_assoc,PowerSeries.mul_inv_cancel _ h,one_mul,mul_one,
    derivative_XU,add_sub_cancel_left]

theorem derivative_zero (h : d⁄dX F = 0) (hc : constantCoeff F = 1) : F = 1 := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,hc]
  | succ n =>
    have he := coeff_derivative F n
    rw [h,map_zero] at he
    rw [coeff_one,ite_eq_right (Nat.succ_ne_zero _)]
    exact (mul_eq_zero.mp he.symm).resolve_right (by positivity)

theorem jac_injective (hf : constantCoeff F ≠ 0)
    (hc : constantCoeff F = constantCoeff G) (he : jac F = jac G) : F = G := by
  have hg : constantCoeff G ≠ 0 := hc ▸ hf
  have hq : F*G⁻¹ = 1 := by
    apply derivative_zero
    · apply mul_left_cancel₀ (X_ne_zero (R:=ℚ))
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_inv',mul_zero]
      have hu := unit_ode hf
      rw [he] at hu
      linear_combination G⁻¹ * hu - (F*G⁻¹^2) * (unit_ode hg) -
        (F*G⁻¹*(jac G-1)) * (PowerSeries.inv_mul_cancel _ hg)
    · rw [map_mul,constantCoeff_inv,hc,mul_inv_cancel₀ hg]
  have hq' := congrArg (· * G) hq
  rw [mul_assoc,PowerSeries.inv_mul_cancel _ hg,mul_one,one_mul] at hq'
  exact hq'

theorem central_injective (hf : constantCoeff F ≠ 0)
    (hc : constantCoeff F = constantCoeff G) (he : central F = central G) : F = G := by
  obtain ⟨U,T,h,rfl⟩ := unit_parameters hf
  obtain ⟨V,S,h',rfl⟩ := unit_parameters (A:=G) (hc ▸ hf)
  rw [ev_cc h.zero,ev_cc h'.zero] at hc
  rw [inverse_central h,inverse_central h'] at he
  obtain rfl := jac_injective h.nz hc he
  rw [eq_rev h.nz h.zero h.backward,eq_rev h'.nz h'.zero h'.backward]

end Barry
