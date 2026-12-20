import Continuant

open Finset
namespace CatalanHankel
variable {R : Type*} [CommRing R]

open Matrix
variable {n : ℕ}

abbrev Square (R : Type*) (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) R

def pivot (X : Square R n) : Square R n :=
  of fun i j => if j = 0 then (if i = Fin.last n then (-1)^n else 0) else X i j

def lastMinor (X : Square R n) : Matrix (Fin n) (Fin n) R :=
  X.submatrix Fin.castSucc Fin.succ

theorem pivot_det (X : Square R n) : (pivot X).det = (lastMinor X).det := by
  have g : (pivot X).submatrix (Fin.last n).succAbove Fin.succ = lastMinor X := by
    ext i j
    simp [pivot,lastMinor,submatrix_apply]
  rw [det_succ_column_zero,sum_eq_single (Fin.last n),g,Fin.val_last]
  · simp [pivot,← mul_pow]
  · intro i _ h
    simp [pivot,h]
  · simp

def core (X : Square R n) := (pivot X).adjugate * X

theorem core_rest (X : Square R n) (h : (lastMinor X).det = 1)
    (i j : Fin (n+1)) (hj : j ≠ 0) : core X i j = (1 : Square R n) i j := by
  have g : core X i j = ((pivot X).adjugate * pivot X) i j := by
    simp only [core, Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    rw [show pivot X k j = X k j by simp [pivot,hj]]
  rw [g, adjugate_mul,pivot_det,h,one_smul]

def arrow (a : R) (n : ℕ) : Square R n := diagonal fun j => if j=0 then a else 1

theorem arrow_det (a : R) (n : ℕ) : (arrow a n).det = a := by
  simp [arrow]

theorem difference (M : Square R n)
    (h : ∀ i j : Fin (n+1), j ≠ 0 → M i j = (1 : Square R n) i j) :
    ∃ W : Square R n, W.det = 1 ∧ M * W = arrow M.det n := by
  let D := arrow (M 0 0) n
  let E := M - D
  have u (i j : Fin (n+1)) (hj : j ≠ 0) : E i j = 0 := by
    simp only [E,D,arrow,Matrix.sub_apply,h i j hj,Matrix.one_apply,diagonal_apply]
    by_cases h' : i = j
    · simp [h',hj]
    simp [h']
  have v (j : Fin (n+1)) : E 0 j = 0 := by
    by_cases hj : j=0
    · simp [hj,E,D,arrow]
    exact u _ _ hj
  have t : M * E = E := by
    ext i j
    rw [Matrix.mul_apply]
    trans ∑ k : Fin (n+1), (1 : Square R n) i k * E k j
    · apply sum_congr rfl
      intro k _
      by_cases hk : k=0
      · simp [hk,v]
      rw [h i k hk]
    rw [← Matrix.mul_apply,one_mul]
  have w : (1-E).det = 1 := by
    rw [det_of_isLowerTriangular]
    · apply prod_eq_one
      intro i _
      simp only [Matrix.sub_apply,Matrix.one_apply_eq]
      by_cases hi : i=0
      · simp [hi,v]
      simp [u i i hi]
    intro i j hij
    have g : i < j := hij
    have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) g).ne'
    simp [g.ne,u i j hj]
  have eq : M * (1-E) = D := by
    rw [mul_sub,mul_one,t]
    exact sub_sub_cancel _ _
  have e := congrArg Matrix.det eq
  rw [det_mul,w,mul_one,show D=arrow (M 0 0) n by rfl,arrow_det] at e
  exact ⟨1-E,w,by rw [eq,e]⟩

theorem pivot_elimination (X : Square R n) (h : (lastMinor X).det = 1) :
    ∃ V W : Square R n, V.det = 1 ∧ W.det = 1 ∧ V * X * W = arrow X.det n := by
  obtain ⟨W,w,hW⟩ := difference (core X) (core_rest X h)
  have g : (pivot X).adjugate.det = 1 := by rw [det_adjugate,pivot_det,h,one_pow]
  refine ⟨_,W,g,w,?_⟩
  unfold core at hW
  rw [hW,det_mul,g,one_mul]

end CatalanHankel
