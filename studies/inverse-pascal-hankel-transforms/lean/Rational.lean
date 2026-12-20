import Factors
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

variable (r : R)

def num : PowerSeries R := 1+X-C (r+2)*X^2-C r*X^3
def den : PowerSeries R := 1-C (2*(r+2))*X^2+C (r^2)*X^4
def out := num r * invOfUnit (den r) 1

theorem rat : mk (E r) * den r = num r := by
  have f (S : PowerSeries R) : S*den r = S-C (2*(r+2))*(S*X^2)+C (r^2)*(S*X^4) := by
    unfold den
    ring
  rw [f]
  ext n
  simp only [num,map_sub,map_add,coeff_C_mul,coeff_mul_X_pow',coeff_mk,coeff_one,coeff_X]
  match n with
  | 0 => norm_num [E]
  | 1 => norm_num [E]
  | 2 => norm_num [E];ring
  | 3 => norm_num [E];ring
  | n+4 =>
    rw [ite_eq_left (show 2≤n+4 by omega),ite_eq_left (show 4≤n+4 by omega),Nat.add_sub_cancel,
      show n+4-2=n+2 by omega,E]
    simp

theorem rational (n : ℕ) : coeff n (out r)= E r n := by
  rw [out,←rat,mul_assoc,mul_invOfUnit _ _ (by simp [den]),mul_one,coeff_mk]

theorem twice (n : ℕ) : 2*n.choose 2+n=n*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

theorem firstPower (n : ℕ) :
    n.choose 2 + (n+1)/2=(n*n+1)/2 := by
  have := twice n
  omega

theorem secondPower (n : ℕ) : n.choose 2+n/2=2*(n*n/4) := by
  have e : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  obtain ⟨k,h|h⟩ := e <;> subst n
  · have := twice (2*k)
    rw [show 2*k*(2*k)=4*(k*k) by ring] at *
    omega
  · have := twice (2*k+1)
    rw [show (2*k+1)*(2*k+1)=4*(k*k)+4*k+1 by ring] at *
    omega

end InvPascal
