import Degrees
open Finset Polynomial
noncomputable section
namespace Barry
variable {R : Type*} [CommRing R]

variable (a b : R)

def parameter : ℕ → R
  | 0 => a
  | _+1 => 2*a

def row (n : ℕ) := P (parameter a) (a^2) b n

theorem rowStep (n : ℕ) :
    row a b (n+2) =
      X * row a b (n+1) + C (2*a) * row a b (n+1) -
      C (a^2) * row a b n + C b * (X * row a b n) := by
  unfold row
  rw [P,parameter,L,add_mul,sub_mul,mul_assoc,sub_sub_eq_add_sub]
  ring

theorem first (n : ℕ) : (row a b n).coeff 0 = a^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [row,P]
  | one => simp [row,P,parameter]
  | more n ih jh =>
    rw [rowStep]
    have hX (p : R[X]) : (X*p).coeff 0 = 0 := by simp [coeff_mul]
    simp only [coeff_add,coeff_sub,coeff_C_mul,hX,ih,jh,pow_succ]
    ring

theorem recurrence (n k : ℕ) :
    (row a b (n+2)).coeff (k+1) - 2*a*(row a b (n+1)).coeff (k+1) +
    a^2*(row a b n).coeff (k+1) =
    (row a b (n+1)).coeff k + b*(row a b n).coeff k := by
  rw [rowStep]
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_mul]
  ring

end Barry
