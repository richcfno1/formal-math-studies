import Common
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

def Jacobi (F V : PowerSeries R) (a c b : R) : Prop :=
    F=1+X*(C a * F+C b*(F*(X*V))) ∧ V=1+X*(C c*V+C b*(X*V*V))

def col (F V : PowerSeries R) (b : R) (j : ℕ) := F*(C b*X*V)^j

variable {F V : PowerSeries R} {a c b : R}

theorem start (h : Jacobi F V a c b) (i : ℕ) :
    coeff (i+1) F = a * coeff i F + coeff i (col F V b 1) := by
  have e : F=1+X*(C a*F+col F V b 1) := h.1.trans (by simp only [col,pow_one];ring)
  exact (congrArg (coeff (i+1)) e).trans (by simp [coeff_succ_X_mul,coeff_C_mul])

theorem colstep (h : Jacobi F V a c b) (i j : ℕ) :
    coeff (i+1) (col F V b (j+1)) =
    b * coeff i (col F V b j) + c * coeff i (col F V b (j+1)) +
      coeff i (col F V b (j+2)) := by
  have eq : col F V b (j+1) = X *
      (C b*col F V b j + C c*col F V b (j+1) + col F V b (j+2)) := by
    simp only [col,pow_succ]
    linear_combination F*(C b*X*V)^j * C b * X * h.2
  exact (congrArg (coeff (i+1)) eq).trans (by simp [coeff_succ_X_mul,coeff_C_mul])

theorem colinc (F V : PowerSeries R) (b : R) (j : ℕ) :
    col F V b (j+1) = X * (C b * (V*col F V b j)) := by
  rw [col,col,pow_succ]
  ring

theorem colHigh (F V : PowerSeries R) (b : R) {i j : ℕ} (h : i<j) :
    coeff i (col F V b j)=0 := by
  have eq : col F V b j = F*(C b*V)^j*X^j := by
    rw [col,mul_assoc F,←mul_pow,show C b*V*X=C b*X*V by ring]
  rw [eq,coeff_mul_X_pow',ite_eq_right (by omega)]

theorem colDiag (h : Jacobi F V a c b) (i : ℕ) : coeff i (col F V b i)=b^i := by
  have f : constantCoeff F=1 := by simpa using congrArg constantCoeff h.1
  have v : constantCoeff V=1 := by simpa using congrArg constantCoeff h.2
  have eq : col F V b i = F*(C b*V)^i*X^i := by
    rw [col,mul_assoc F,←mul_pow,show C b*V*X=C b*X*V by ring]
  rw [eq,coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff]
  simp [f,v]

end InvPascal
