import MatrixForm

open Finset
namespace CatalanHankel
variable {R : Type*} [CommRing R]

open Matrix

def nextD (d : ℕ → R) (j : ℕ) := d (j+1)

theorem minor_zero (d : ℕ → R) (n : ℕ) :
    (tri d (n+1)).submatrix Fin.succ (0 : Fin (n+1)).succAbove = tri (nextD d) n := by
  ext i j
  simp [submatrix_apply,tri,nextD,entry]

def skipped (d : ℕ → R) (n : ℕ) :=
    (tri d (n+2)).submatrix Fin.succ (0 : Fin (n+1)).succ.succAbove

theorem skip_zero (d : ℕ → R) (n : ℕ) :
    (skipped d n).submatrix (0 : Fin (n+1)).succAbove Fin.succ = tri (nextD (nextD d)) n := by
  ext i j
  simp [skipped,submatrix_apply,tri,entry,nextD]

theorem skip_col (d : ℕ → R) (n : ℕ) (i : Fin (n+1)) :
    skipped d n i 0 = if i = 0 then 1 else 0 := by
  simp [skipped,submatrix_apply,tri,entry]

theorem skip_det (d : ℕ → R) (n : ℕ) :
    (skipped d n).det = (tri (nextD (nextD d)) n).det := by
  rw [det_succ_column_zero,Fin.sum_univ_succ,sum_eq_zero]
  · rw [skip_zero]; simp [skip_col]
  intro i _
  simp [skip_col]

theorem continuant (d : ℕ → R) (n : ℕ) :
    (tri d (n+2)).det = d 0 * (tri (nextD d) (n+1)).det -
        (tri (nextD (nextD d)) n).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ,Fin.sum_univ_succ,sum_eq_zero]
  · have e : tri d (n+2) 0 (0 : Fin (n+1)).succ = 1 := by simp [tri,entry]
    have g : tri d (n+2) 0 0 = d 0 := by simp [tri,entry]
    rw [g,e,minor_zero,← skip_det d n]
    simp only [skipped, Fin.val_zero, Fin.val_succ]
    ring
  intro i _
  simp [tri,entry]

def U (t : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | i+2 => t * U t (i+1) - U t i

theorem flat (t : R) (n : ℕ) : (tri (fun _ => t) n).det = U t (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [det_fin_zero,U]
  | one => simp [tri,entry,U]
  | more n ih0 ih1 =>
    rw [continuant]
    change t * (tri (fun _ => t) (n+1)).det - (tri (fun _ => t) n).det = _
    rw [ih1,ih0,← show U t (n+1+2) = t * U t (n+1+1) - U t (n+1) by rw [U]]

theorem moment_det (A B : R) (n : ℕ) :
    (hankel (transform (seed A B)) (n+1)).det = -U (2+B) n := by
  rw [determinant]
  cases n with
  | zero => simp [tri,diagT,entry,U]
  | succ n =>
    rw [continuant,show diagT A B 0 = 0 by rfl,zero_mul,zero_sub]
    exact congrArg Neg.neg (flat (2+B) n)

end CatalanHankel
