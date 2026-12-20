import Laplace
open Finset Polynomial
noncomputable section
namespace Jacob

open Matrix

def closed (r : ℕ) (x : ℚ) :=
  if r=0 then (2*x+1)^2 else if r=1 then 3*(2*x+1)*(2*x+2)*(2*x+3)/2 else -(2*x+3)^2

set_option maxHeartbeats 5000000 in
theorem det0 (x : ℚ) :
    (box 5 (data5 (3*x+0) 0)).det = 108 * closed 0 x := by
  rw [d5eq]
  simp only [d4eq,d3eq,submatrix_apply,box,of_apply]
  norm_num [Fin.succAbove,Fin.lt_def,data5,d3,u,v,closed]
  ring

set_option maxHeartbeats 5000000 in
theorem det1 (x : ℚ) :
    (box 5 (data5 (3*x+1) 1)).det = 108 * closed 1 x := by
  rw [d5eq]
  simp only [d4eq,d3eq,submatrix_apply,box,of_apply]
  norm_num [Fin.succAbove,Fin.lt_def,data5,d3,u,v,closed]
  ring

set_option maxHeartbeats 5000000 in
theorem det2 (x : ℚ) :
    (box 5 (data5 (3*x+2) 2)).det = 108 * closed 2 x := by
  rw [d5eq]
  simp only [d4eq,d3eq,submatrix_apply,box,of_apply]
  norm_num [Fin.succAbove,Fin.lt_def,data5,d3,u,v,closed]
  ring

end Jacob
