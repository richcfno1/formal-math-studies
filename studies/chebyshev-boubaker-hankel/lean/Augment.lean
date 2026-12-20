import Common
namespace Boubaker
noncomputable section
open Matrix Finset
variable {R : Type*} [CommRing R]

def turn (n : ℕ) := finRotate (n+2)*finRotate (n+2)

theorem turn_val (n : ℕ) (i : Fin (n+2)) :
    (turn n i).val = if i.val < n then i.val + 2 else i.val-n := by
  rw [turn,Equiv.Perm.mul_apply,finRotate_apply,finRotate_apply,Fin.val_add_one]
  simp only [Fin.ext_iff,Fin.val_last,Fin.val_add_one]
  split_ifs <;> first | contradiction | omega

theorem det_turn (n : ℕ) (A : Matrix (Fin (n+2)) (Fin (n+2)) R) :
    (A.submatrix id (turn n)).det=A.det := by
  rw [det_permute',turn,map_mul,sign_finRotate,←mul_pow]
  simp

def extended (T : ℕ → ℕ → R) (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) R :=
  of fun i j => if i.val<n then T i.val j.val else if i=j then 1 else 0

def corner (T : ℕ → ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  of fun i j => T i.val j.val

theorem det_ext (T : ℕ → ℕ → R) (n : ℕ) : (extended T n).det = (corner T n).det := by
  let B : Matrix (Fin n) (Fin 2) R := of fun i j => T i.val (n+j.val)
  have e : (extended T n).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (corner T n) B 0 1 := by
    ext i j
    cases i <;> cases j
    · simp [extended,corner]
    · simp [extended,B]
    · simp [extended,Fin.ext_iff,show ∀ i : Fin 2, ∀ j : Fin n, n+i.val ≠ j.val from
        fun _ _ => by omega]
    · simp [extended,Fin.ext_iff,Matrix.one_apply]
  rw [←det_submatrix_equiv_self finSumFinEquiv,e,det_fromBlocks_zero₂₁,det_one,mul_one]

def change (x y : ℕ → R) (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) R :=
  of fun i j => if j.val=0 then x i.val else if j.val=1 then y i.val else
    if i=j then 1 else 0

theorem det_change {x y : ℕ → R} (x0 : x 0=1) (y0 : y 0=0) (y1 : y 1=1) (n : ℕ) :
    (change x y n).det=1 := by
  have tri : (change x y n).IsLowerTriangular := by
    intro i j h
    change i.val < j.val at h
    rw [change,of_apply,ite_eq_right (by omega)]
    split
    · rw [show i.val=0 by omega,y0]
    rw [ite_eq_right (by omega)]
  rw [det_of_isLowerTriangular _ tri]
  apply prod_eq_one
  intro i _
  rw [change,of_apply]
  split_ifs with a b
  · rw [a,x0]
  · rw [b,y1]
  · rfl
  · contradiction

end
end Boubaker
