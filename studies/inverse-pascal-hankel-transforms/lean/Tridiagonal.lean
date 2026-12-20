import Common
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

open Matrix

def band (a c v u w : R) (i j : ℕ) :=
    (if i=j then if i=0 then a else c else 0) + (if i=j+1 then v else 0) +
    (if i+1=j then if i=0 then u else w else 0)

def tr (a c v u w : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => band a c v u w i.val j.val

variable (a c v u w : R)

def skip (n : ℕ) := (tr a c v u w (n+2)).submatrix Fin.succ (0 : Fin (n+1)).succ.succAbove

theorem skipDet (n : ℕ) :
    (skip a c v u w n).det = v * (tr c c v w w n).det := by
  have h (i : Fin (n+1)) : skip a c v u w n i 0 = if i=0 then v else 0 := by
    simp [skip,tr,band]
  have e : (skip a c v u w n).submatrix (0 : Fin (n+1)).succAbove Fin.succ =
      tr c c v w w n := by
    ext i j
    simp [skip,tr,band]
  rw [det_succ_column_zero,Fin.sum_univ_succ,sum_eq_zero]
  · rw [e];simp [h]
  intro i _
  simp [h]

theorem expand (n : ℕ) : (tr a c v u w (n+2)).det =
    a*(tr c c v w w (n+1)).det - u*v*(tr c c v w w n).det := by
  have m : (tr a c v u w (n+2)).submatrix Fin.succ (0 : Fin (n+2)).succAbove =
      tr c c v w w (n+1) := by
    ext i j
    simp [tr,band]
  have h : tr a c v u w (n+2) 0 (0 : Fin (n+1)).succ = u := by simp [tr,band]
  have g : tr a c v u w (n+2) 0 0 = a := by simp [tr,band]
  rw [det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ,sum_eq_zero]
  · rw [g,h,m]
    simp only [Fin.val_zero,Fin.val_succ]
    have y := skipDet a c v u w n
    unfold skip at y
    rw [y]
    ring
  intro i _
  simp [tr,band]

theorem recur (n : ℕ) :
    (tr a c v u w (n+3)).det =
      c*(tr a c v u w (n+2)).det - w*v*(tr a c v u w (n+1)).det := by
  cases n with
  | zero =>
    rw [expand,expand,expand]
    simp [tr,band]
    ring
  | succ n =>
    rw [expand a c v u w (n+2),expand a c v u w (n+1),expand a c v u w n,
      expand c c v w w (n+1),expand c c v w w n]
    ring

end InvPascal
