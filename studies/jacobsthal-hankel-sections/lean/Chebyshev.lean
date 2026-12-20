import Moments
open Finset Polynomial
noncomputable section
namespace Jacob

def P : ℕ → ℚ[X]
  | 0 => C 2
  | 1 => X-C 2
  | n+2 => (X-C 2)*P (n+1)-P n

theorem bound : ∀ i, (P i).natDegree ≤ i
  | 0 => by simp [P]
  | 1 => by simp [P]
  | n+2 => by
    rw [P]
    exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le
      (show (X-C 2 : ℚ[X]).natDegree ≤ 1 by simp) (bound (n+1))) (bound n)).trans (by omega)

theorem top : ∀ i, (P (i+1)).coeff (i+1)=1
  | 0 => by simp [P]
  | i+1 => by
    rw [P,sub_mul,coeff_sub,coeff_sub,coeff_X_mul,top i,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((bound (i+1)).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((bound i).trans_lt (by omega))]
    ring

theorem tail_apply (i : ℕ) (p : ℚ[X]) : tail i p = lam (X^i*p) := rfl

theorem ortho (j i : ℕ) : tail i (P j) = 2*bin (2*i) (i+j) := by
  induction j using Nat.twoStepInduction generalizing i with
  | zero =>
    rw [P,tail_apply,mul_comm,←mul_one (C 2),mul_assoc,one_mul,cscale,lm,cb,Nat.add_zero]
  | one =>
    rw [P,tail_apply,mul_sub,mul_comm (X^i) (C 2),←pow_succ,map_sub,cscale,lm,lm,next,cb]
    ring
  | more j ha hb =>
    have recu : tail i (P (j+2)) =
        tail (i+1) (P (j+1))-2*tail i (P (j+1))-tail i (P j) := by
      rw [P,tail_apply,mul_sub,←mul_assoc,mul_sub,mul_comm (X^i) (C 2),
        ←pow_succ,sub_mul,mul_assoc (C 2),map_sub,map_sub,cscale]
      rfl
    rw [recu,hb,hb,ha,show 2*(i+1)=2*i+1+1 by omega,
      show i+1+(j+1)=i+j+1+1 by omega,advance (2*i+1) (i+j+1),
      advance (2*i) (i+j),advance (2*i) (i+j+1),Nat.add_assoc,Nat.add_assoc]
    ring

theorem diagonalTail (i : ℕ) : tail i (P i)=2 := by
  simp [ortho,bin,two_mul]

theorem highTail {i j : ℕ} (h : i<j) : tail i (P j)=0 := by
  rw [ortho,bin,Nat.choose_eq_zero_of_lt (by omega)]
  simp

theorem nuShift (p : ℚ[X]) : nu (X*p) = nu p + lam p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [mul_add,map_add,hf,hg,map_add,map_add]
    ring
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mul_left_comm,←pow_succ',cscale,cscale,cscale,nm,nm,lm,
      accum,sum_range_succ,←accum,mul_add]

theorem nuRec (j : ℕ) : nu (P (j+2)) = -nu (P (j+1)) - nu (P j) := by
  have e := highTail (i:=0) (j:=j+1) (by omega)
  rw [tail_apply,pow_zero,one_mul] at e
  rw [P,sub_mul,map_sub,map_sub,cscale,nuShift,e]
  ring

end Jacob
