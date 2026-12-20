import Reciprocal
import Transforms
import Rational
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

variable (r : R)

def direct (U : PowerSeries R) := 1+(X-X^2)*U
def twist (V : PowerSeries R) := 1+X-X^2+C r*X^3*V

def value (n : ℕ) := r^(n.choose 2)*(r+1)^((n*n+1)/2)*coeff n (out r)
def other (n : ℕ) := r^(n.choose 2)*(r+1)^(2*((n-1)*(n-1)/4))*coeff n (out r)

theorem basicCoeff (U : PowerSeries R) (k : ℕ) :
    -coeff (k+2) (direct U) = coeff k U - coeff (k+1) U := by
  have e : direct U=1+X*U-X*(X*U) := by unfold direct;ring
  rw [e]
  simp [coeff_succ_X_mul]

theorem main_det (S U V : PowerSeries R)
    (hi : S*direct U=1)
    (h : Jacobi U V (-r) (-(2*r+1)) (r*(r+1))) (n : ℕ) : hankel S n = value r n := by
  let Q : PowerSeries R := mk fun j => coeff j U - coeff (j+1) U
  have hq (j : ℕ) : coeff j Q=coeff j U-coeff (j+1) U := coeff_mk _ _
  rw [reciprocal _ _ hi (by simp [direct]) Q (fun k => (basicCoeff U k).trans (hq k).symm),
    firstDet h hq,show 1- -r=r+1 by ring,show 1- -(2*r+1)=2*(r+1) by ring,←plain,plainClosed,
    value,rational,mul_pow,←firstPower,pow_add]
  ring

theorem companion (S V : PowerSeries R) (hi : S*twist r V=1)
    (h : Jacobi V V (-(2*(r+1))) (-(2*(r+1))) (r*(r+1))) (n : ℕ) :
    hankel S n = other r n := by
  let Q := 1-C r*(X*V)
  have hd : twist r V = 1+X-X*(X*Q) := by unfold twist Q;ring
  have eq (k : ℕ) : -coeff (k+2) (twist r V)=coeff k Q := by
    rw [hd]
    simp [coeff_succ_X_mul,coeff_X]
  rw [reciprocal _ _ hi (by simp [twist]) Q eq]
  cases n with
  | zero => simp [other,rational,E]
  | succ n =>
    have e (k : ℕ) : coeff (k+1) Q = -r * coeff k V := by
      simp [Q,coeff_C_mul,coeff_succ_X_mul]
    have hf : (-r)^n * (tr 1 (-(2*(r+1))) 1 (-r) (r*(r+1)) (n+1)).det =
        r^n * ((r+1)^(n/2)*E r (n+1)) := by
      rw [←factorClosed,factor,neg_eq_neg_one_mul r,mul_pow]
      ring
    rw [secondDet h (by simp [Q]) e, mul_right_comm, hf,other,rational,mul_pow,
      Nat.choose_succ_succ,Nat.choose_one_right,Nat.add_sub_cancel,←secondPower,pow_add,pow_add (r+1)]
    ring

end InvPascal
