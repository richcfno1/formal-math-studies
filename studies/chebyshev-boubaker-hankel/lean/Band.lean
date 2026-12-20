import Polynomials
namespace Boubaker
noncomputable section
open Polynomial
variable {R : Type*} [CommRing R]
variable (r s : R)

def delta (i j : ℕ) (a : R) := if j=i then a else 0

def T : ℕ → ℕ → R
  | 0,j => delta 0 j 1 + delta 2 j 1
  | 1,j => delta 1 j (2-s) + delta 2 j r + delta 3 j 1
  | i+2,j => delta i j 1 + delta (i+1) j r + delta (i+2) j 2 + delta (i+3) j r + delta (i+4) j 1

def prev (a : ℕ → R) : ℕ → R
  | 0 => -r*a 0
  | 1 => (1-s)*a 0
  | i+2 => a (i+1)

def step (a : ℕ → R) (i : ℕ) := a (i+1)+prev r s a i

theorem stepT (i j : ℕ) : step r s (fun t => T r s t j) i = step r s (T r s i) j := by
  match i,j with
  | 0,0 | 0,1 | 0,2 | 0,3 | 0,_+4
  | 1,0 | 1,1 | 1,2 | 1,3 | 1,_+4
  | 2,0 | 2,1 | 2,2 | 2,3 | 2,_+4
  | 3,0 | 3,1 | 3,2 | 3,3 | 3,_+4
  | _+4,0 | _+4,1 | _+4,2 | _+4,3 | _+4,_+4 =>
    simp [step,prev,T,delta,show (2:R)=1+1 by ring,sub_eq_add_neg,add_comm,add_assoc,add_left_comm]

def M (i j : ℕ) := mu (D r s) (P r s i * P r s j)

theorem stepM (i j : ℕ) : step r s (M r s j) i =
    mu (D r s) (P r s j * (X * P r s i)) := by
  match i with
  | 0 =>
    rw [step,prev,M,M,pzero,pone,mul_one,mul_one,mul_add,map_add,mul_comm _ (C r),scale]
    ring
  | 1 =>
    have h : X*P r s 1 = P r s 2 + C (1-s)*P r s 0 := by
      have e := prelation r s 0
      rw [pzero] at e
      rw [pzero,map_sub,map_one]
      simp only [ite_true] at e
      linear_combination -e
    rw [step,prev,M,M,h,mul_add,map_add,mul_left_comm _ (C _),scale]
  | i+2 =>
    have h := prelation r s (i+1)
    rw [ite_eq_right (by omega),map_zero,add_zero] at h
    rw [step,prev,M,M,←h,mul_add,map_add]

theorem nextM (i j : ℕ) :
    step r s (fun t => M r s t j) i = step r s (M r s i) j := by
  have e : (fun t => M r s t j)=M r s j := by funext t;rw [M,M,mul_comm]
  rw [e,stepM,stepM]; congr 1;ring

theorem MT (i j : ℕ) : M r s i j = T r s i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    cases i with
    | zero => rw [M,pzero,one_mul,eval,T,delta,delta]
    | succ i =>
      have a := nextM r s i j
      have b := stepT r s i j
      have e : M r s i = T r s i := funext (ih i (by omega))
      rw [e] at a
      have u : prev r s (fun t => M r s t j) i = prev r s (fun t => T r s t j) i := by
        match i with
        | 0 | 1 | _+2 => rw [prev,prev,ih _ (by omega)]
      exact add_right_cancel (a.trans b.symm |>.trans (congrArg (T r s (i+1) j + ·) u.symm))

def band (n : ℕ) : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => T r s i.val j.val

theorem reduce (n : ℕ) : (H (D r s) n).det = (band r s n).det := by
  rw [gramDet _ (P r s) (pdegree r s) (plead r s)]
  exact congrArg Matrix.det (Matrix.ext fun i j => MT r s i.val j.val)

end
end Boubaker
