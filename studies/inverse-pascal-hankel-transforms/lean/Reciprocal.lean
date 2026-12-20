import Convolution
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

open Matrix
variable (F D : PowerSeries R)

def lower (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.val ≤ i.val then coeff (i.val-j.val) D else 0

theorem detLower (hd : coeff 0 D=1) (n : ℕ) : (lower D n).det = 1 := by
  rw [det_of_isLowerTriangular]
  · simp [lower,hd]
  intro i j h
  simp only [lower,of_apply,ite_eq_right (show ¬j.val ≤ i.val from Nat.not_le.mpr h)]

theorem trimmed (n : ℕ) (i : Fin n) (f : ℕ → R) :
    ∑ k : Fin n, f k.val * lower D n i k =
      ∑ k ∈ range (i.val+1), f k * coeff (i.val-k) D := by
  simp only [lower,of_apply,mul_ite,mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ i.val then f k * coeff (i.val-k) D else 0),
    ←sum_filter]
  congr 1
  ext j
  simp
  omega

theorem congruence (n : ℕ) (i j : Fin n) :
    (lower D n * H F n * (lower D n).transpose) i j = cross F D i.val j.val := by
  have e (k : Fin n) : (lower D n * H F n) i k = block F D i.val k.val := by
    rw [Matrix.mul_apply,block,←trimmed D n i (fun r => coeff (r+k.val) F)]
    exact sum_congr rfl fun l _ => mul_comm _ _
  rw [Matrix.mul_apply]
  simp only [e,transpose_apply]
  exact trimmed D n j (block F D i.val)

theorem reciprocal (h : F*D=1) (hd : coeff 0 D=1) (Q : PowerSeries R)
    (hq : ∀ k, -coeff (k+2) D=coeff k Q) (n : ℕ) :
    hankel F n = (H Q n).det := by
  let A := lower D (n+1) * H F (n+1) * (lower D (n+1)).transpose
  have e : A.det = hankel F n := by
    unfold A hankel
    rw [det_mul,det_mul,det_transpose,detLower _ hd,one_mul,mul_one]
  rw [← e,det_succ_row_zero,sum_eq_single (0 : Fin (n+1))]
  · have m : A.submatrix Fin.succ (0 : Fin (n+1)).succAbove = H Q n := by
      ext i j
      simp only [A,submatrix_apply,Fin.succAbove_zero,congruence,Fin.val_succ,
        interior _ _ h hd,hq]
      rfl
    rw [m]
    simp [A,congruence,crossCol _ _ h hd]
  · intro i _ hi
    simp [A,congruence,crossRow _ _ h hd,show i.val≠0 from fun e => hi (Fin.ext e)]
  · simp

end InvPascal
