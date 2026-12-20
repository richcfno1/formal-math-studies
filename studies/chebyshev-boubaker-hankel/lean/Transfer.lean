import Augment
namespace Boubaker
noncomputable section
open Matrix Finset
variable {R : Type*} [CommRing R]
variable {T : ℕ → ℕ → R} {x y : ℕ → R} {n : ℕ}

def Solves (T : ℕ → ℕ → R) (x : ℕ → R) : Prop :=
    ∀ n i : ℕ, i<n → ∑ k ∈ range (n+2), T i k * x k = 0

def moved (T : ℕ → ℕ → R) (x y : ℕ → R) (n : ℕ) :=
    (extended T n * change x y n).submatrix id (turn n)

theorem middle (T : ℕ → ℕ → R) (x y : ℕ → R)
    {i j : Fin (n+2)} (hi : i.val<n) (hj : j.val<n) :
    moved T x y n i j=T i.val (j.val+2) := by
  have f : (turn n j).val=j.val+2 := by rw [turn_val,ite_eq_left hj]
  simp only [moved,submatrix_apply,id_eq,Matrix.mul_apply,extended,of_apply,ite_eq_left hi,change,
    ite_eq_right (by omega : (turn n j).val ≠ 0),ite_eq_right (by omega : (turn n j).val ≠ 1)]
  simp [f]

theorem edge (h : Solves T x) (g : Solves T y)
    {i j : Fin (n+2)} (hi : i.val<n) (hj : n ≤ j.val) :
    moved T x y n i j=0 := by
  rw [moved,submatrix_apply,Matrix.mul_apply]
  simp only [id_eq,extended,of_apply,ite_eq_left hi,change,turn_val,ite_eq_right (not_lt.mpr hj)]
  rcases (show j.val-n=0 ∨ j.val-n=1 by omega) with e|e
  · simp only [e,ite_true]
    rw [Fin.sum_univ_eq_sum_range (fun k => T i.val k*x k)]
    exact h _ _ hi
  simp only [e,ite_true,one_ne_zero,ite_false]
  rw [Fin.sum_univ_eq_sum_range (fun k => T i.val k*y k)]
  exact g _ _ hi

theorem bottom (T : ℕ → ℕ → R) (x y : ℕ → R)
    {i j : Fin (n+2)} (hi : n ≤ i.val) (hj : n ≤ j.val) :
    moved T x y n i j=if j.val-n=0 then x i.val else y i.val := by
  rw [moved,submatrix_apply,Matrix.mul_apply]
  simp only [id_eq,extended,of_apply,ite_eq_right (not_lt.mpr hi)]
  simp [change,turn_val,not_lt.mpr hj]
  have h : (turn n j).val=j.val-n := by rw [turn_val,ite_eq_right (not_lt.mpr hj)]
  simp only [Fin.ext_iff,Fin.val_zero,h]
  split_ifs <;> first | rfl | omega

def wedge (x y : ℕ → R) (n : ℕ) := x n*y (n+1)-y n*x (n+1)

theorem transfer (n : ℕ) (h : Solves T x) (g : Solves T y)
    (x0 : x 0=1) (y0 : y 0=0) (y1 : y 1=1)
    (upper : ∀ i j, i<j → T i (j+2)=0) (monic : ∀ i, T i (i+2)=1) :
    (corner T n).det=wedge x y n := by
  let A : Matrix (Fin n) (Fin n) R := of fun i j => T i.val (j.val+2)
  let U : Matrix (Fin 2) (Fin n) R :=
    of fun i j => moved T x y n (Fin.natAdd n i) (Fin.castAdd 2 j)
  let V : Matrix (Fin 2) (Fin 2) R :=
    of fun i j => if j.val=0 then x (n+i.val) else y (n+i.val)
  have t : A.IsLowerTriangular := fun i j d => upper i.val j.val d
  have m : A.det=1 := by
    rw [det_of_isLowerTriangular _ t]
    exact prod_eq_one fun i _ => monic _
  have v : V.det=wedge x y n := by simp [det_fin_two,V,wedge]
  have e : (moved T x y n).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks A 0 U V := by
    ext i j
    cases i <;> cases j
    · rw [submatrix_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_left,
        middle T x y (by simp) (by simp),fromBlocks_apply₁₁];rfl
    · rw [submatrix_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
        edge h g (by simp) (by simp),fromBlocks_apply₁₂];rfl
    · rfl
    · rw [submatrix_apply,finSumFinEquiv_apply_right,finSumFinEquiv_apply_right,
        bottom T x y (by simp) (by simp),fromBlocks_apply₂₂]
      simp [V]
  have p := congrArg Matrix.det e
  rw [det_submatrix_equiv_self,moved,det_turn,det_mul,det_ext,det_change x0 y0 y1,mul_one,
    det_fromBlocks_zero₁₂,m,v,one_mul] at p
  exact p

end
end Boubaker
