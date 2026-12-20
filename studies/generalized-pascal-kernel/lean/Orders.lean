import Flag
import Journal
open Finset Polynomial
noncomputable section
namespace Barry
variable {R : Type*} [Field R]

open Matrix
variable (a b : R)

def shifted (x : R) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
   rightMat (a^2) b (parameter a) n * translateMat x n

theorem sameRank (x : R) (n : ℕ) :
    (D a b n).rank = (shifted a b x n).rank := by
  rw [sourceFactor,rank_mul_eq_right_of_det_ne_zero _ _ (by rw [det_transpose,leftDet];exact one_ne_zero),
    shifted,rank_mul_eq_left_of_det_ne_zero _ _ (by rw [translateDet];exact one_ne_zero)]

theorem shiftEntry (x : R) (n : ℕ) (i j : Fin (n+1)) :
    shifted a b x n i j =
    ((taylor x (L (a^2) b))^(n-i.val) * taylor x (row a b i.val)).coeff j.val := by
  rw [shifted,Matrix.mul_apply]
  exact (translateRow x _ n (degreeT (parameter a) (a^2) b (Nat.le_of_lt_succ i.isLt)) j).trans
    (by rw [T,taylor_mul,taylor_pow];rfl)

def W (n : ℕ) := taylor (-(2*a)) (row a b n)

theorem shiftL (h : a*(a+2*b)=0) :
    taylor (-(2*a)) (L (a^2) b) = C (-b)*X := by
  rw [L,map_sub,taylor_mul,taylor_C,taylor_C,taylor_X]
  have hc := congrArg (C : R →+* R[X]) h
  simp only [map_neg,map_mul,map_add,map_ofNat,map_zero,map_pow] at hc ⊢
  linear_combination hc

theorem Wstep (h : a*(a+2*b)=0) (n : ℕ) :
    W a b (n+2) = X*(W a b (n+1) + C b * W a b n) := by
  unfold W row
  rw [P,map_sub,taylor_mul,taylor_mul,shiftL _ _ h,map_add,taylor_X,taylor_C,parameter,map_neg,map_neg]
  ring

theorem pair (h : a*(a+2*b)=0) (k : ℕ) :
    ∃ p q : R[X], W a b (2*k) = X^k*p ∧ W a b (2*k+1) = X^k*q ∧
      (a=0 → p.coeff 0=b^k) ∧ q.coeff 0 = -(a*b^k) := by
  induction k with
  | zero =>
    refine ⟨1,X-C a,?_,?_,?_,?_⟩
    · simp [W,row,P]
    · simp [W,row,P,parameter];rw [map_ofNat];ring
    · simp
    · simp
  | succ k ih =>
    obtain ⟨p,q,hp,hq,p0,q0⟩ := ih
    let m := q+C b*p
    refine ⟨m,X*m+C b*q,?_,?_,?_,?_⟩
    · rw [show 2*(k+1)=2*k+2 by omega,Wstep _ _ h,hq,hp,pow_succ]
      unfold m
      ring
    · rw [show 2*(k+1)+1=2*k+1+2 by omega,Wstep _ _ h,Wstep _ _ h (2*k),hq,hp,pow_succ]
      unfold m
      ring
    · intro e
      simp [m,q0,p0 e,e,pow_succ']
    · have hx : (X*m).coeff 0 = 0 := by simp [coeff_mul]
      rw [coeff_add,hx,coeff_C_mul,q0,pow_succ]
      ring

theorem entryOrder (h : a*(a+2*b)=0) {n : ℕ} {i : Fin (n+1)}
    (j : Fin (n+1)) {k : ℕ} {p : R[X]} (e : W a b i.val = X^k*p) :
    shifted a b (-(2*a)) n i j =
    if n-i.val+k ≤ j.val then (-b)^(n-i.val)*p.coeff (j.val-(n-i.val+k)) else 0 := by
  rw [shiftEntry,shiftL _ _ h,←W,e,mul_pow,←map_pow,
    mul_assoc,←mul_assoc (X^(n-i.val)),←pow_add,coeff_C_mul,coeff_X_pow_mul',mul_ite,mul_zero]

end Barry
