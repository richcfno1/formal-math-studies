import Value
open Finset Polynomial
noncomputable section
namespace Barry
variable {R : Type*} [CommRing R]

open Matrix

def frame {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j => Fin.lastCases (fun k : Fin (n+1) => if k.val = n then (1:R) else 0)
    (fun r k => Fin.lastCases 0 (M r) k) i j

theorem frameUp {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    frame M i.castSucc j.castSucc = M i j := by simp [frame]

theorem frameDet {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (frame M).det = M.det := by
  rw [det_succ_row _ (Fin.last n),sum_eq_single (Fin.last n)]
  · have h : (frame M).submatrix (Fin.last n).succAbove (Fin.last n).succAbove = M := by
      ext i j
      simp only [submatrix_apply,Fin.succAbove_last,frameUp]
    rw [h]
    simp [frame,← two_mul,pow_mul]
  · intro j _ h
    have : j.val ≠ n := fun he => h (Fin.ext he)
    simp [frame,this]
  · simp

variable (A B : R)

theorem bandShift (p : R[X]) (n : ℕ) (i : Fin n) (j : Fin (n+1)) :
    band A B n p i.castSucc j = (L A B * X^i.val).coeff j.val := by
  rw [bandUp,L,sub_mul,mul_assoc,←pow_succ',coeff_sub,coeff_C_mul,coeff_C_mul,
     coeff_X_pow,coeff_X_pow]
  simp [mul_ite]

theorem applyBand (p q : R[X]) (n : ℕ) (h : p.natDegree < n) (j : Fin (n+1)) :
    ∑ i : Fin n, p.coeff i.val * band A B n q i.castSucc j = (L A B * p).coeff j.val := by
  have hs : (∑ i : Fin n, C (p.coeff i.val) * X^i.val) = p := by
    rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X^i),← as_sum_range_C_mul_X_pow' _ h]
  conv => rhs; rw [←hs, Finset.mul_sum,finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [bandShift,mul_left_comm,coeff_C_mul]

variable (c : ℕ → R)

def rightMat (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j => (T c A B n i.val).coeff j.val

theorem factor (n : ℕ) :
    rightMat A B c (n+1) =
    frame (rightMat A B c n) * band A B (n+1) (P c A B (n+1)) := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last =>
    simp [frame,rightMat,bandLast,T,fun i : Fin (n+1) => i.isLt.ne]
  | cast i =>
    simp only [frameUp,show frame (rightMat A B c n) i.castSucc (Fin.last (n+1)) = 0 by
        simp [frame],zero_mul,add_zero]
    simp only [rightMat,Matrix.of_apply,Fin.val_castSucc]
    rw [applyBand A B _ _ _ ((degreeT c A B (Nat.le_of_lt_succ i.isLt)).trans_lt (Nat.lt_succ_self n)),
      Tsucc _ _ _ (Nat.le_of_lt_succ i.isLt)]

theorem detRight (n : ℕ) :
    (rightMat A B c n).det = ∏ k ∈ range n, prod c A B (k+1) := by
  induction n with
  | zero => simp [rightMat,T,P]
  | succ n ih =>
    rw [factor,det_mul,frameDet,ih,prod_range_succ]
    exact congrArg _ (E_row c A B (n+1))

end Barry
