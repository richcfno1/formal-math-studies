import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Barry
open PowerSeries
abbrev Series := PowerSeries ℚ

def evalAt (P T : Series) : Series := P.subst T
scoped infixl:71 " ⟪⟫ " => evalAt

variable {U T : Series}

theorem has (h : constantCoeff T = 0) : HasSubst T :=
  HasSubst.of_constantCoeff_zero h

theorem ev_add (h : constantCoeff T = 0) (F G : Series) :
    (F+G) ⟪⟫ T = F ⟪⟫ T + G ⟪⟫ T := subst_add (has h) _ _

theorem ev_mul (h : constantCoeff T = 0) (F G : Series) :
    (F*G) ⟪⟫ T = F ⟪⟫ T * G ⟪⟫ T := subst_mul (has h) _ _

theorem ev_pow (h : constantCoeff T = 0) (F : Series) (n : ℕ) :
    (F^n) ⟪⟫ T = (F ⟪⟫ T)^n := subst_pow (has h) _ _

theorem ev_one (_h : constantCoeff T = 0) : 1 ⟪⟫ T = 1 := by
  have u : C (1:ℚ) ⟪⟫ T = C 1 := subst_C _
  simpa using u

theorem ev_neg (h : constantCoeff T = 0) (F : Series) :
    (-F) ⟪⟫ T = -(F ⟪⟫ T) := by
  have u : C (0:ℚ) ⟪⟫ T = C 0 := subst_C _
  simp only [map_zero] at u
  apply eq_neg_of_add_eq_zero_left
  rw [← ev_add h,neg_add_cancel,u]

theorem ev_const (a : ℚ) (T : Series) : C a ⟪⟫ T = C a := subst_C _

theorem ev_X (h : constantCoeff T = 0) : X ⟪⟫ T = T := subst_X (has h)

theorem ev_id (F : Series) : F ⟪⟫ X = F := X_subst F

theorem ev_comp (h : constantCoeff T = 0) (hu : constantCoeff U = 0) (F : Series) :
    F ⟪⟫ T ⟪⟫ U = F ⟪⟫ (T ⟪⟫ U) := subst_comp_subst_apply (has h) (has hu) F

theorem ev_cc (h : constantCoeff T = 0) (P : Series) :
    constantCoeff (P ⟪⟫ T) = constantCoeff P :=
  constantCoeff_subst_of_constantCoeff_zero h P

theorem ev_inv (h : constantCoeff T = 0) (hu : constantCoeff U ≠ 0) :
    U⁻¹ ⟪⟫ T = (U ⟪⟫ T)⁻¹ := by
  have h1 : constantCoeff (U ⟪⟫ T) ≠ 0 := by rw [ev_cc h];exact hu
  have h2 := ev_mul h U⁻¹ U
  rw [PowerSeries.inv_mul_cancel U hu,ev_one h] at h2
  calc
    _ = U⁻¹ ⟪⟫ T * (U ⟪⟫ T * (U ⟪⟫ T)⁻¹) := by
      rw [PowerSeries.mul_inv_cancel _ h1,mul_one]
    _ = _ := by rw [← mul_assoc,← h2,one_mul]

theorem cc_XU (U : Series) : constantCoeff (X*U) = 0 := by simp

theorem derivative_XU (U : Series) : d⁄dX (X*U) = U + X*d⁄dX U := by
  rw [Derivation.leibniz,derivative_X,smul_eq_mul,smul_eq_mul,mul_one,add_comm]

theorem residue_zero (h : constantCoeff U ≠ 0) (n : ℕ) :
    coeff (n+1) ((U⁻¹)^(n+2) * d⁄dX (X*U)) = 0 := by
  have d := coeff_derivative ((U⁻¹)^(n+1)) n
  rw [derivative_pow,derivative_inv',Nat.add_sub_cancel] at d
  have e : (↑(n+1:ℕ):Series)*U⁻¹^n*(-U⁻¹^2*d⁄dX U) =
      -((↑(n+1:ℕ):Series)*(U⁻¹^(n+2)*d⁄dX U)) := by rw [pow_add];ring
  rw [e,map_neg,coeff_natCast_mul,Nat.cast_succ] at d
  rw [derivative_XU,mul_add,map_add,pow_succ U⁻¹ (n+1),mul_assoc,
    PowerSeries.inv_mul_cancel _ h,mul_one,← pow_succ,mul_left_comm,coeff_succ_X_mul]
  apply mul_left_cancel₀ (by positivity : ((n:ℚ)+1) ≠ 0)
  linarith only [d]

theorem split_series (P : Series) : ∃ F, P = C (constantCoeff P) + X*F := by
  obtain ⟨F,h⟩ := (X_dvd_iff (φ:=P-C (constantCoeff P))).mpr (by simp)
  exact ⟨F,by rw [← h];ring⟩

theorem change_of_variable (h : constantCoeff U ≠ 0) (P : Series) (n : ℕ) :
    coeff n P = coeff n ((U⁻¹)^(n+1) * d⁄dX (X*U) * (P ⟪⟫ (X*U))) := by
  induction n generalizing P with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,derivative_XU]
    simp [ev_cc (cc_XU U),inv_mul_cancel₀ h]
  | succ n ih =>
    obtain ⟨F,he⟩ := split_series P
    rw [he,ev_add (cc_XU _),ev_const,ev_mul (cc_XU _),ev_X (cc_XU _),
      mul_add,map_add,map_add,coeff_mul_C,residue_zero h,zero_mul,zero_add,coeff_C]
    have hh : U⁻¹^(n+1+1)*d⁄dX (X*U)*(X*U*(F ⟪⟫ (X*U))) =
        X*(U⁻¹^(n+1)*d⁄dX (X*U)*(F ⟪⟫ (X*U))) := by
      rw [pow_succ]
      linear_combination (X * U⁻¹^(n+1) * d⁄dX (X*U) * (F ⟪⟫ (X*U))) *
        (PowerSeries.inv_mul_cancel U h)
    rw [hh,coeff_succ_X_mul,coeff_succ_X_mul,← ih]
    simp

end Barry
