import Common
import Mathlib.GroupTheory.Perm.Fin
open Finset Polynomial
noncomputable section
namespace Jacob

open Matrix
abbrev Table := ℕ → ℕ → ℚ

def box (n : ℕ) (f : Table) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => f i.val j.val

theorem cut (f : Table) (a b : ℕ) (z : ∀ i < a, ∀ j < b, f i (a+j) = 0) :
    (box (a+b) f).det = (box a f).det * (box b (fun i j => f (a+i) (a+j))).det := by
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  rw [←det_submatrix_equiv_self e, ←det_fromBlocks_zero₁₂ _ (Matrix.of
    fun (i : Fin b) (j : Fin a) => f (a+i.val) j.val)]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [e,box,fromBlocks,z]

theorem rotates (n : ℕ) (i : Fin (n+1)) (k : ℕ) :
    (((finRotate (n+1))^k) i).val = (i.val+k)%(n+1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,finRotate_apply,Fin.val_add,ih,Fin.val_one',
      Nat.add_mod_mod,Nat.mod_add_mod,add_assoc]

theorem turn (f : Table) (n : ℕ) :
    (box (n+5) (fun i j => f ((i+5)%(n+5)) j)).det = (-1)^n * (box (n+5) f).det := by
  have eq : box (n+5) (fun i j => f ((i+5)%(n+5)) j) =
      (box (n+5) f).submatrix (⇑(finRotate (n+5)^5)) id := by
    ext i j
    simp only [box,Matrix.of_apply,submatrix_apply,id_eq,rotates]
  rw [eq,det_permute,map_pow,sign_finRotate,show n+5-1=n+4 by omega,pow_add]
  norm_num
  left
  rw [←pow_mul,show n*5=n+2*(n*2) by omega,pow_add,pow_mul]
  norm_num

theorem lowerFive (f : Table) (n : ℕ) (z : ∀ i < n, ∀ j < 5, f (i+5) (n+j) = 0) :
    (-1)^n * (box (n+5) f).det = (box n (fun i j => f (i+5) j)).det *
      (box 5 (fun i j => f i (n+j))).det := by
  rw [←turn,cut]
  · have h₁ : box n (fun i j => f ((i+5)%(n+5)) j) = box n (fun i j => f (i+5) j) := by
      ext i j
      simp only [box,of_apply,Nat.mod_eq_of_lt (show i.val+5<n+5 by omega)]
    rw [h₁]
    congr 2
    ext i j
    have h : (n+i.val+5)%(n+5)=i.val := by
      rw [show n+i.val+5=i.val+(n+5) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    simp [box,h]
  · intro i hi j hj
    rw [Nat.mod_eq_of_lt (by omega)]
    exact z i hi j hj

end Jacob
