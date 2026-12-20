import Central

noncomputable section
namespace Barry
open PowerSeries

variable {A G : Series} {a : ℚ}

def primitive (G : Series) : Series :=
  mk fun n => if n = 0 then 0 else coeff n G / n

theorem primitive_cc (G : Series) : constantCoeff (primitive G) = 0 := by
  rw [primitive,constantCoeff_mk,ite_eq_left rfl]

theorem primitive_eq (h : constantCoeff G = 1) :
    1+X*d⁄dX (primitive G) = G := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,h]
  | succ n =>
    rw [map_add,coeff_one,ite_eq_right (Nat.succ_ne_zero _),zero_add,coeff_succ_X_mul,
      coeff_derivative,primitive,coeff_mk,ite_eq_right (Nat.succ_ne_zero _),
      Nat.cast_succ,div_mul_cancel₀ _ (by positivity)]

def integratingFactor (a : ℚ) (G : Series) : Series := C a * ((exp ℚ) ⟪⟫ primitive G)

theorem factor_cc (a : ℚ) (G : Series) : constantCoeff (integratingFactor a G) = a := by
  rw [integratingFactor,map_mul,ev_cc (primitive_cc G),constantCoeff_exp,
    constantCoeff_C,mul_one]

theorem factor_nz (ha : a ≠ 0) (G : Series) : constantCoeff (integratingFactor a G) ≠ 0 :=
  by rw [factor_cc];exact ha

theorem factor_jac (ha : a ≠ 0) (h : constantCoeff G = 1) :
    jac (integratingFactor a G) = G := by
  have hd : d⁄dX (integratingFactor a G) = integratingFactor a G * d⁄dX (primitive G) := by
    rw [integratingFactor,Derivation.leibniz,derivative_C,smul_zero,add_zero,smul_eq_mul,
      chain (primitive_cc G),derivative_exp,mul_assoc]
  have he : d⁄dX (X * integratingFactor a G) = integratingFactor a G * G := by
    rw [derivative_XU,hd]
    linear_combination integratingFactor a G * primitive_eq h
  rw [jac,he,← mul_assoc,PowerSeries.inv_mul_cancel _ (factor_nz ha G),one_mul]

def antecedentFor (ha : a ≠ 0) (G : Series) : Series :=
  integratingFactor a G ⟪⟫ rev _ (factor_nz ha G)

theorem antecedentFor_cc (ha : a ≠ 0) (G : Series) :
    constantCoeff (antecedentFor ha G) = a := by
  rw [antecedentFor,ev_cc (rev_inverse (factor_nz ha G)).zero,factor_cc]

theorem antecedentFor_central (ha : a ≠ 0) (h : constantCoeff G = 1) :
    central (antecedentFor ha G) = G := by
  rw [antecedentFor,inverse_central (rev_inverse (factor_nz ha G)),factor_jac ha h]

theorem unit_classification (ha : a ≠ 0) :
    (∃! A, constantCoeff A = a ∧ central A = G) ↔ constantCoeff G = 1 := by
  constructor
  · rintro ⟨A,⟨_,rfl⟩,_⟩
    exact central_cc _
  · intro h
    refine ⟨antecedentFor ha G,⟨antecedentFor_cc ha G,antecedentFor_central ha h⟩,?_⟩
    rintro B ⟨hb,hg⟩
    exact central_injective (hb.symm ▸ ha) (hb.trans (antecedentFor_cc ha G).symm)
      (hg.trans (antecedentFor_central ha h).symm)

theorem geometric_of_nonunit (h : constantCoeff A = 0) (n : ℕ) :
    coeff n (central A) = (coeff 1 A)^n := by
  obtain ⟨Q,rfl⟩ := X_dvd_iff.mpr h
  rw [central_coeff,mul_pow]
  have hs := coeff_X_pow_mul (Q^n) n 0
  rw [zero_add,coeff_zero_eq_constantCoeff_apply,map_pow] at hs
  rw [hs,show 1=0+1 by rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]

theorem nonunit_classification (h : constantCoeff A = 0) :
    central A = G ↔ ∀ n : ℕ, coeff n G = (coeff 1 A)^n := by
  constructor
  · rintro rfl
    exact geometric_of_nonunit h
  · intro he
    exact PowerSeries.ext fun n => (geometric_of_nonunit h n).trans (he n).symm

end Barry
