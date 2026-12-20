import Degrees
open Finset Polynomial
noncomputable section
namespace Barry
variable {R : Type*} [CommRing R]

open Matrix
variable (A B : R)

def band (n : ℕ) (p : R[X]) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of (fun i j => if i.val = n then p.coeff j.val
    else (if j.val = i.val then A else 0) - (if j.val = i.val+1 then B else 0))

def E (n : ℕ) (p : R[X]) := (band A B n p).det

theorem bandLast (n : ℕ) (p : R[X]) (j : Fin (n+1)) :
    band A B n p (Fin.last n) j = p.coeff j.val := by simp [band]

theorem bandUp (n : ℕ) (p : R[X]) (i : Fin n) (j : Fin (n+1)) :
    band A B n p i.castSucc j = (if j.val = i.val then A else 0) -
      (if j.val = i.val+1 then B else 0) := by simp [band,i.isLt.ne]

theorem fixedMinor (n : ℕ) (p q : R[X]) (j : Fin (n+1)) :
    (band A B n p).submatrix (Fin.last n).succAbove j.succAbove =
    (band A B n q).submatrix (Fin.last n).succAbove j.succAbove := by
  ext i k
  simp only [submatrix_apply,Fin.succAbove_last,bandUp]

theorem E_add (n : ℕ) (p q : R[X]) :
    E A B n (p+q) = E A B n p + E A B n q := by
  unfold E
  rw [det_succ_row _ (Fin.last n),det_succ_row (band A B n p) (Fin.last n),
    det_succ_row (band A B n q) (Fin.last n),← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [fixedMinor A B n (p+q) p, fixedMinor A B n q p, bandLast,bandLast,bandLast,coeff_add]
  ring

theorem E_scale (n : ℕ) (s : R) (p : R[X]) :
    E A B n (C s*p) = s * E A B n p := by
  unfold E
  rw [det_succ_row _ (Fin.last n),det_succ_row (band A B n p) (Fin.last n),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [fixedMinor A B n (C s*p) p,bandLast,bandLast,coeff_C_mul]
  ring

theorem E_X (n : ℕ) (p : R[X]) :
    E A B (n+1) (X*p) = A * E A B n p := by
  unfold E
  rw [det_succ_column_zero,sum_eq_single (0 : Fin (n+2))]
  · simp only [Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
    have aux : band A B (n+1) (X*p) 0 0 = A := by simp [band]
    rw [aux]
    congr 2
    ext i j
    by_cases h : i.val = n
    · simp [band,h,coeff_X_mul]
    · simp [band,h]
  · intro i _ hi
    have : i.val ≠ 0 := fun e => hi (Fin.ext e)
    simp [band,Ne.symm this]
  · simp

theorem E_low (n : ℕ) (p : R[X]) (hp : p.natDegree ≤ n) :
    E A B (n+1) p = B * E A B n p := by
  have hz : p.coeff (n+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  unfold E
  rw [det_succ_column _ (Fin.last (n+1)),sum_eq_single (Fin.last n).castSucc]
  · have minor : (band A B (n+1) p).submatrix
        (Fin.last n).castSucc.succAbove (Fin.last (n+1)).succAbove = band A B n p := by
      ext i j
      induction i using Fin.lastCases with
      | last => simp [Fin.succAbove,band]
      | cast i =>
        have h : i.castSucc.castSucc < (Fin.last n).castSucc := by
          simp [Fin.castSucc_lt_last]
        simp only [Fin.succAbove,ite_eq_left h,submatrix_apply,Fin.succAbove_last,
          bandUp,Fin.val_castSucc]
    rw [minor,bandUp]
    simp only [Fin.val_castSucc,Fin.val_last, Nat.succ_ne_self, ↓reduceIte, zero_sub,
      show n+(n+1)=2*n+1 by omega, pow_succ,pow_mul]
    ring
  · intro i _ hi
    have h : i.val ≠ n := fun e => hi (Fin.ext e)
    by_cases g : i.val = n+1
    · simp [band,g,hz]
    · simp [band,g,Ne.symm g,Ne.symm h]
  · simp

end Barry
