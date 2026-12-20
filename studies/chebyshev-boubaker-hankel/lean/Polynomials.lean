import Source
import Gram
namespace Boubaker
noncomputable section
open PowerSeries Finset
variable {R : Type*} [CommRing R]
variable (r s : R)

def P (i : ℕ) : Polynomial R :=
  ∑ k ∈ range (i+1), Polynomial.C (coeff i (g r s*f^k)) * Polynomial.X^k

theorem coeffs (k n : ℕ) (F : ℕ → Polynomial R) :
    (∑ i ∈ range n, F i).coeff k = ∑ i ∈ range n, (F i).coeff k := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,Polynomial.coeff_add,ih,sum_range_succ]

theorem coefficient (i k : ℕ) :
    (P r s i).coeff k = coeff i (g r s*f^k) := by
  rw [P,coeffs]
  simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero,
    sum_ite_eq,mem_range]
  split
  · rfl
  exact (vanish _ f_zero (by omega)).symm

theorem pdegree (i : ℕ) : (P r s i).natDegree ≤ i :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k h => by rw [coefficient,vanish _ f_zero h]

theorem plead (i : ℕ) : (P r s i).coeff i = 1 := by
  rw [coefficient,f,mul_pow,mul_comm (X^i),←mul_assoc,coeff_mul_X_pow',
      ite_eq_left le_rfl, Nat.sub_self,coeff_zero_eq_constantCoeff]
  simp [g,inv,constantCoeff_invOfUnit]

theorem pzero : P r s 0=1 := by
  rw [Polynomial.as_sum_range_C_mul_X_pow' (P r s 0) (Nat.lt_succ_of_le (pdegree r s 0))]
  simp [plead]

theorem cone : (P r s 1).coeff 0=r := by
  rw [coefficient,pow_zero,mul_one]
  have d : g r s*(1+X^2)=1+C r*X+C s*X^2 := by
    rw [g,mul_assoc,leftOne (by simp),mul_one]
  have h := congrArg (coeff 1) d
  rw [mul_add,mul_one,map_add,coeff_mul_X_pow',ite_eq_right (by decide),add_zero] at h
  simpa [coeff_C_mul,coeff_X_pow,coeff_X] using h

theorem pone : P r s 1 = Polynomial.X+Polynomial.C r := by
  rw [Polynomial.as_sum_range_C_mul_X_pow' (P r s 1) (Nat.lt_succ_of_le (pdegree r s 1))]
  rw [sum_range_succ,sum_range_succ,sum_range_zero,plead,cone];simp [add_comm]

theorem eval (i : ℕ) : mu (D r s) (P r s i) =
    (if i=0 then 1 else 0)+(if i=2 then 1 else 0) := by
  have t := interp (g r s) (D r s) f_zero i (i+1) (by omega)
  rw [transform,map_add,coeff_one,coeff_X_pow] at t
  rw [P,map_sum,t]
  exact sum_congr rfl fun j _ => by rw [scale,mono]

theorem prelation (i : ℕ) :
    P r s (i+2)+P r s i = Polynomial.X*P r s (i+1)+
      Polynomial.C (if i=0 then s else 0) := by
  ext k
  rw [Polynomial.coeff_add,coefficient,coefficient,Polynomial.coeff_add]
  have h : coeff (i+2) ((g r s*f^k)*(1+X^2)) =
      coeff (i+2) (g r s*f^k)+ coeff i (g r s*f^k) := by
    rw [mul_add,mul_one,map_add,coeff_mul_X_pow',ite_eq_left (by omega),Nat.add_sub_cancel]
  rw [←h]
  cases k with
  | zero =>
    rw [pow_zero,mul_one,g,mul_assoc,leftOne (by simp),mul_one]
    simp [coeff_one,coeff_C_mul,coeff_X_pow,mul_comm Polynomial.X]
  | succ k =>
    rw [Polynomial.coeff_X_mul,coefficient,pow_succ,←mul_assoc, mul_assoc (g r s*f^k)]
    have eq : (f : PowerSeries R)*(1+X^2) = X := by rw [f,mul_assoc,leftOne (by simp),mul_one]
    rw [eq,mul_comm _ X,coeff_succ_X_mul]
    simp

end
end Boubaker
