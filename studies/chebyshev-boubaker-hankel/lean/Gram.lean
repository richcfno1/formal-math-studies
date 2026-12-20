import Common
open Finset Polynomial
noncomputable section
namespace Boubaker
variable {R : Type*} [CommRing R]

abbrev Form (R : Type*) [CommRing R] := R[X] →ₗ[R] R

def mu (F : PowerSeries R) : Form R :=
  lsum fun i => PowerSeries.coeff i F • LinearMap.id

theorem mono (F : PowerSeries R) (i : ℕ) : mu F (X^i) = PowerSeries.coeff i F := by
  rw [mu,lsum_apply,←monomial_one_right_eq_X_pow,sum_monomial_index] <;> simp

theorem scale (f : Form R) (a : R) (p : R[X]) : f (C a*p)=a*f p := by
  rw [←smul_eq_C_mul,map_smul,smul_eq_mul]

open Matrix


def Gram (F : PowerSeries R) (P : ℕ → R[X]) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => mu F (P i.val * P j.val)

def base (P : ℕ → R[X]) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (P i.val).coeff j.val

theorem gramDet (F : PowerSeries R) (P : ℕ → R[X])
    (hp : ∀ i, (P i).natDegree ≤ i) (ht : ∀ i, (P i).coeff i = 1) (n : ℕ) :
    (H F n).det = (Gram F P n).det := by
  have e (p : R[X]) (h : p.natDegree < n) (q : R[X]) :
      mu F (p*q) = ∑ i : Fin n, p.coeff i.val * mu F (X^i.val*q) := by
    conv => lhs;rw [as_sum_range_C_mul_X_pow' _ h,sum_mul,map_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i*mu F (X^i*q))]
    exact sum_congr rfl fun i _ => by rw [mul_assoc,scale]
  have l (i j : Fin n) : (base P n * H F n) i j = mu F (P i.val*X^j.val) := by
    rw [Matrix.mul_apply,e _ ((hp _).trans_lt i.isLt)]
    exact sum_congr rfl fun k _ => by rw [←pow_add,mono];rfl
  have eq : Gram F P n = base P n * H F n * (base P n).transpose := by
    ext i j
    rw [Gram,of_apply,mul_comm,e _ ((hp _).trans_lt j.isLt),Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [l,mul_comm (X^k.val),mul_comm]
    rfl
  have tri : (base P n).IsLowerTriangular := fun i j h =>
    coeff_eq_zero_of_natDegree_lt ((hp i.val).trans_lt h)
  have d : (base P n).det=1 := by
    rw [det_of_isLowerTriangular _ tri]
    simp [base,ht]
  rw [eq,det_mul,det_mul,det_transpose,d,one_mul,mul_one]

end Boubaker
