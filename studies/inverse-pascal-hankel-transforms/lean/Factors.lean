import Tridiagonal
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

variable (r : R)

def E : ℕ → R
  | 0 => 1
  | 1 => 1
  | 2 => r+2
  | 3 => r+4
  | n+4 => 2*(r+2)*E (n+2)-r^2*E n

def factor (n : ℕ) := (-1:R)^n * (tr 1 (-(2*(r+1))) 1 (-r) (r*(r+1)) (n+1)).det
def plain (n : ℕ) := (tr (r+1) (2*(r+1)) (-1) (-(r*(r+1))) (-(r*(r+1))) n).det

theorem factorRec (n : ℕ) :
    factor r (n+2) = 2*(r+1)*factor r (n+1)-r*(r+1)*factor r n := by
  unfold factor
  rw [recur,pow_succ,pow_succ]
  ring

theorem factorJump (n : ℕ) : factor r (n+4) = (r+1)*(2*(r+2))*factor r (n+2) -
    (r+1)^2*r^2*factor r n := by
  linear_combination factorRec r (n+2) + 2*(r+1)*factorRec r (n+1) + r*(r+1)*factorRec r n

theorem connection (n : ℕ) : plain r (n+1) = (r+1)*factor r n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [plain,factor,tr,band]
  | one =>
    unfold plain factor
    rw [expand,expand]
    simp [tr,band]
    ring
  | more n hi hj =>
    have recu : plain r (n+3) = 2*(r+1)*plain r (n+2)-r*(r+1)*plain r (n+1) := by
      unfold plain
      rw [recur]
      ring
    rw [recu,factorRec,hi,hj]
    ring

theorem factorClosed (n : ℕ) : factor r n = (r+1)^(n/2)*E r (n+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [factor,tr,band,E]
    | 1 =>
      rw [factor,expand,Matrix.det_fin_one]
      norm_num [tr,band,E]
      ring
    | 2 =>
      rw [factorRec,ih 1 (by decide),ih 0 (by decide)]
      norm_num [E]
      ring
    | 3 =>
      rw [factorRec,ih 2 (by decide),ih 1 (by decide)]
      norm_num [E]
      ring
    | n+4 =>
      rw [factorJump,ih (n+2) (by omega),ih n (by omega),show n+4+1=n+1+4 by omega,E,
        show (n+4)/2=n/2+2 by omega,show (n+2)/2=n/2+1 by omega,pow_add (r+1),pow_succ (r+1)]
      ring

theorem plainClosed (n : ℕ) : plain r n = (r+1)^((n+1)/2)*E r n := by
  cases n with
  | zero => simp [plain,E]
  | succ n =>
    rw [connection,factorClosed,show (n+1+1)/2=n/2+1 by omega,pow_succ']
    ring

end InvPascal
