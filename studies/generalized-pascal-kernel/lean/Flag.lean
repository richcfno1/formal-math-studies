import Frame
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Taylor
open Finset Polynomial
noncomputable section
namespace Barry
variable {R : Type*} [Field R]

open Matrix

theorem flagRank {n r : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (hr : r ≤ n)
    (zeroes : ∀ i j, j.val+r<n → M i j = 0)
    (key : ∀ t ≤ r, ∃ i, (∀ j : Fin (n+1), j.val+t<n → M i j = 0) ∧
      M i ⟨n-t,by omega⟩ ≠ 0) :
    M.rank = r+1 := by
  let f : Fin (r+1) → Fin (n+1) := fun t => ⟨n-t.val,by omega⟩
  apply Nat.le_antisymm
  · let U : Matrix (Fin (n+1)) (Fin (r+1)) R := M.submatrix id f
    let V : Matrix (Fin (r+1)) (Fin (n+1)) R := Matrix.of fun t j => if f t = j then 1 else 0
    have e : M=U*V := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [U,V,submatrix_apply,id_eq,of_apply,mul_ite,mul_one,mul_zero]
      by_cases h : j.val+r<n
      · rw [zeroes i j h]
        symm
        refine sum_eq_zero fun t _ => ?_
        have : f t ≠ j := fun he => by have eq := congrArg Fin.val he; simp [f] at eq; omega
        rw [ite_eq_right this]
      · let k : Fin (r+1) := ⟨n-j.val,by omega⟩
        have hk : f k = j := Fin.ext (by simp [f,k]; omega)
        rw [sum_eq_single k,hk,ite_eq_left rfl]
        · intro t _ ht
          have : f t ≠ j := fun he => ht (Fin.ext (by have eq := congrArg Fin.val he; simp [f] at eq; simp [k]; omega))
          rw [ite_eq_right this]
        · simp
    rw [e]
    exact (rank_mul_le_left U V).trans (by simpa using rank_le_card_width U)
  · have h : ∀ t : Fin (r+1), ∃ i, (∀ j : Fin (n+1), j.val+t.val<n → M i j = 0) ∧
        M i (f t) ≠ 0 := fun t => key t.val (by omega)
    choose g hg using h
    have tri : (M.submatrix g f).IsLowerTriangular := by
      intro i j hij
      apply (hg i).1
      change i.val < j.val at hij
      simp only [f]
      omega
    have full : (M.submatrix g f).det ≠ 0 := by
      rw [det_of_isLowerTriangular _ tri]
      exact prod_ne_zero_iff.mpr fun i _ => (hg i).2
    simpa only [rank_of_det_ne_zero full,Fintype.card_fin] using rank_submatrix_le M g f

def translateMat (x : R) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j => ((X+C x)^i.val).coeff j.val

theorem translateDet (x : R) (n : ℕ) : (translateMat x n).det = 1 := by
  rw [det_of_isLowerTriangular]
  · apply prod_eq_one
    intro i _
    simpa [translateMat,natDegree_pow] using ((monic_X_add_C x).pow i.val).coeff_natDegree
  · intro i j h
    exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow,natDegree_X_add_C,mul_one];exact h)

theorem translateRow (x : R) (p : R[X]) (n : ℕ) (h : p.natDegree ≤ n) (j : Fin (n+1)) :
    ∑ i : Fin (n+1), p.coeff i.val * translateMat x n i j = (taylor x p).coeff j.val := by
  have hs : (∑ i : Fin (n+1), C (p.coeff i.val) * X^i.val) = p := by
    rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X^i),
      ← as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le h)]
  conv => rhs; rw [←hs,map_sum,finsetSum_coeff]
  simp [translateMat,taylor_mul,coeff_C_mul]

end Barry
