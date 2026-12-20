import Singular
open Finset Polynomial
noncomputable section
namespace Barry
variable {R : Type*} [Field R]

open Matrix
variable (a b : R)

theorem powers (h : a+b=0) (n : ℕ) : row a b n = (X+C a)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [row,P]
  | one => simp [row,P,parameter]
  | more n hi hj =>
    rw [rowStep,hi,hj,show b= -a by linear_combination h,map_neg,map_mul,map_ofNat,map_pow,pow_succ,pow_succ]
    ring

theorem shiftedPower (h : a+b=0) (n : ℕ) (i j : Fin (n+1)) :
    shifted a b (-a) n i j = a^(n-i.val) * (if j.val=n then 1 else 0) := by
  have hl : taylor (-a) (L (a^2) b) = C a*X := by
    simp only [L,map_sub,taylor_C,taylor_mul,taylor_X,taylor_pow,map_pow,map_neg,
      show b= -a by linear_combination h]
    ring
  rw [shiftEntry,hl,powers _ _ h,taylor_pow,map_add,taylor_X,taylor_C,map_neg,neg_add_cancel_right,
    mul_pow,←map_pow,mul_assoc,←pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt),
    coeff_C_mul,coeff_X_pow]

theorem collapse (h : a+b=0) (n : ℕ) : (D a b n).rank = 1 := by
  rw [sameRank a b (-a)]
  refine flagRank _ (Nat.zero_le _) ?_ ?_
  · intro i j hj
    rw [shiftedPower _ _ h,ite_eq_right (by omega),mul_zero]
  · intro t ht
    have : t=0 := by omega
    subst t
    refine ⟨Fin.last n,?_,?_⟩
    · intro j hj
      rw [shiftedPower _ _ h,ite_eq_right (by omega),mul_zero]
    · rw [shiftedPower _ _ h]
      simp

theorem rank31 [DecidableEq R] (n : ℕ) : (D a b n).rank =
    if a+b=0 then 1 else if a=0 then n/2+1 else if a+2*b=0 then (n+1)/2+1 else n+1 := by
  split
  · exact collapse _ _ ‹_› _
  split
  · subst a
    apply zeroRank
    simpa using ‹(0:R)+b ≠ 0›
  split
  · exact doubleRank _ _ ‹_› ‹_› _
  · have hd : (D a b n).det ≠ 0 := by
      rw [conjecture31]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ‹_›) (pow_ne_zero _ ‹_›)) (pow_ne_zero _ ‹_›)
    rw [rank_of_det_ne_zero hd,Fintype.card_fin]

end Barry
