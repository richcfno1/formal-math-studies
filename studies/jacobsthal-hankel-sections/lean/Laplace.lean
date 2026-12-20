import Five
open Finset Polynomial
noncomputable section
namespace Jacob

open Matrix
def d3 (a b c d e f g h i : ℚ) := a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g

theorem d3eq (A : Matrix (Fin 3) (Fin 3) ℚ) :
    A.det = d3 (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2)
      (A 2 0) (A 2 1) (A 2 2) := det_fin_three _

theorem d4eq (A : Matrix (Fin 4) (Fin 4) ℚ) :
    A.det = A 0 0 * (A.submatrix Fin.succ (Fin.succAbove (0 : Fin 4))).det
      - A 0 1 * (A.submatrix Fin.succ (Fin.succAbove (1 : Fin 4))).det
      + A 0 2 * (A.submatrix Fin.succ (Fin.succAbove (2 : Fin 4))).det
      - A 0 3 * (A.submatrix Fin.succ (Fin.succAbove (3 : Fin 4))).det := by
  rw [det_succ_row_zero]
  norm_num [Fin.sum_univ_succ]
  ring

theorem d5eq (A : Matrix (Fin 5) (Fin 5) ℚ) :
    A.det = A 0 0 * (A.submatrix Fin.succ (Fin.succAbove (0 : Fin 5))).det
      - A 0 1 * (A.submatrix Fin.succ (Fin.succAbove (1 : Fin 5))).det
      + A 0 2 * (A.submatrix Fin.succ (Fin.succAbove (2 : Fin 5))).det
      - A 0 3 * (A.submatrix Fin.succ (Fin.succAbove (3 : Fin 5))).det
      + A 0 4 * (A.submatrix Fin.succ (Fin.succAbove (4 : Fin 5))).det := by
  rw [det_succ_row_zero]
  norm_num [Fin.sum_univ_succ]
  ring

end Jacob
