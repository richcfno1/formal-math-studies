import Chebyshev
open Finset Polynomial
noncomputable section
namespace Jacob

theorem Pzero (n : ℕ) : (P n).coeff 0 = (-1)^n * 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P]
  | more n ha hb =>
    rw [P,sub_mul,coeff_sub,coeff_sub,coeff_X_mul_zero,coeff_C_mul,ha,hb,pow_succ,pow_succ]
    ring

theorem Pone (n : ℕ) : (P n).coeff 1 = -((-1)^n * (n:ℚ)^2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P]
  | more n ha hb =>
    rw [P,sub_mul,coeff_sub,coeff_sub,coeff_X_mul,coeff_C_mul,Pzero,ha,hb,pow_succ,pow_succ]
    push_cast
    ring

theorem Ptwo (n : ℕ) :
    (P n).coeff 2 = (-1)^n * (n:ℚ)^2 * ((n:ℚ)^2-1) / 12 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P,coeff_X]
  | more n ha hb =>
    rw [P,sub_mul,coeff_sub,coeff_sub,coeff_X_mul,coeff_C_mul,Pone,ha,hb,pow_succ,pow_succ]
    push_cast
    ring

def v (k : ℕ) : ℚ := if k%3=0 then 2 else -1
def u (k : ℕ) : ℚ := if k%3=0 then 0 else if k%3=1 then 1 else -1

theorem vstep (k : ℕ) : v (k+2) + v k + v (k+1) = 0 := by
  unfold v
  split_ifs <;> first | omega | norm_num

theorem ustep (k : ℕ) : u (k+2) = -u (k+1) - u k := by
  unfold u
  split_ifs <;> first | omega | norm_num

theorem Pthree (n : ℕ) : eval 3 (P n) = (-1)^n * v n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [P,v]
  | one => norm_num [P,v]
  | more n ha hb =>
    rw [P,eval_sub,eval_mul,eval_sub,eval_X,eval_C,ha,hb,pow_succ,pow_succ]
    linear_combination -((-1:ℚ)^n)*vstep n

theorem Pfour (n : ℕ) : nu (P n) = u n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [P,←mul_one (C 2),←pow_zero (X : ℚ[X]),cscale,nm]
    norm_num [accum,u]
  | one =>
    have e : nu (X^0)=0 := by rw [nm];simp [accum]
    have d : nu (X^1)=1 := by rw [nm];simp [accum,cb,bin]
    rw [P,map_sub,←mul_one (C 2),←pow_zero (X : ℚ[X]),cscale,e,←pow_one X,d]
    norm_num [u]
  | more n ha hb => rw [nuRec,ha,hb,ustep]

end Jacob
