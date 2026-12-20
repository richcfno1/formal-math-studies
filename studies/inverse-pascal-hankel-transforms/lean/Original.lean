import Tail
import Both
import Diagonal
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

variable (r : R)

def T (n : ℕ) := arr (inv (1-X)) (X*(1+C r*X)*inv (1-X)) n

def kappa := X*U r
def h := kappa r * inv (1+kappa r)
def S (n : ℕ) := arr (1-h r) (h r) n

theorem k0 : constantCoeff (kappa r)=0 := by simp [kappa]
theorem h0 : constantCoeff (h r)=0 := by simp [h,k0]

theorem kEq : kappa r + C (r+1)*(kappa r)^2 = X*(1+kappa r) := by
  have e := (mainJac r).2
  unfold kappa U
  simp only [map_neg,map_mul,map_one,map_add,map_ofNat] at e ⊢
  linear_combination -C r*X^2*e

theorem hEq : h r*(1+C r*h r)=X*(1-h r) := by
  have e : inv (1+kappa r)*(1+kappa r)=1 := leftOne (by simp [k0])
  have d := kEq r
  rw [map_add,map_one] at d
  have t : h r*(1+kappa r)=kappa r := by rw [h,mul_assoc,e,mul_one]
  have q : (1-h r)*(1+kappa r)=1 := by rw [sub_mul,t];ring
  have p : h r*(1+C r*h r)*((1+kappa r)*(1+kappa r)) =
      X*(1-h r)*((1+kappa r)*(1+kappa r)) := by
    rw [mul_mul_mul_comm (h r),mul_mul_mul_comm X,t,q,add_mul,mul_assoc (C r),t]
    linear_combination d
  have w : IsUnit (1+kappa r) := ⟨⟨_,_,(mul_comm _ _).trans e,e⟩,rfl⟩
  exact (w.mul w).mul_right_cancel p

theorem Tleft (n : ℕ) : S r n * T r n=1 := by
  have d : (1-h r)*compose (h0 r) (inv (1-X)) = 1 := by
    have e := congrArg (compose (h0 r)) (dvdOne (p:=(1-X:PowerSeries R)) (by simp))
    simpa only [map_mul,map_sub,map_one,compX] using e
  rw [S,T,multiply _ _ (h0 r),map_mul (compose _),map_mul (compose _),map_add,map_one,
    map_mul (compose _),compC,compX,hEq,mul_assoc,d,mul_one,ident]

theorem Tright (n : ℕ) : T r n * S r n=1 := mul_eq_one_comm.mp (Tleft r n)

theorem diagOriginal :
    diag (1-h r) (h r) = inv (direct (U r)) := by
  have e : inv (1+kappa r)*(1+kappa r)=1 := leftOne (by simp [k0])
  have v : 1-h r=inv (1+kappa r) := by unfold h;linear_combination -e
  have d : direct (U r) = 1+kappa r-X*kappa r := by unfold direct kappa;ring
  have f : 1-X*h r = direct (U r)*inv (1+kappa r) := by
    rw [d,h]
    linear_combination -e
  apply diagonalSeries (h0 r)
  rw [f,←mul_assoc,leftOne (by simp [direct]),one_mul,v]

theorem primary (n : ℕ) : hankel (diag (1-h r) (h r)) n = value r n := by
  rw [diagOriginal]
  exact main_det _ _ _ _ (leftOne (by simp [direct])) (mainJac r) _

end InvPascal
