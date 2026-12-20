import Reduction
import Jets
open Finset Polynomial
noncomputable section
namespace Jacob

open Matrix

def data5 (z : ℚ) (r i j : ℕ) : ℚ :=
  let k := z+j
  let e : ℚ := (-1)^j
  if i=0 then e*2 else if i=1 then -(e*k^2) else if i=2 then e*k^2*(k^2-1)/12
  else if i=3 then e*v (r+j) else u (r+j)

def weight (n : ℕ) (i : Fin 5) : ℚ := if i.val<4 then (-1)^n else 1

theorem weightOne (n : ℕ) : ∏ i : Fin 5, weight n i = 1 := by
  norm_num [Fin.prod_univ_succ,weight]
  have e : ((-1:ℚ)^n)^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul];norm_num
  linear_combination ((-1:ℚ)^n * (-1:ℚ)^n + 1)*e

theorem reduceMod (r t j : ℕ) : v (3*t+r+j) = v (r+j) ∧ u (3*t+r+j) = u (r+j) := by
  simp [u,v,show (3*t+r+j)%3=(r+j)%3 by omega]

theorem evalFive (t r : ℕ) : (lastFive (3*t+r)).det =
    (box 5 (data5 (3*(t:ℚ)+r) r)).det := by
  let N := 3*t+r
  have e : lastFive N = Matrix.of (fun i j => weight N i * (box 5 (data5 (3*(t:ℚ)+r) r)) i j) := by
    ext i j
    have hu : u (N+j.val) = u (r+j.val) := (reduceMod _ _ _).2
    have hv : v (N+j.val) = v (r+j.val) := (reduceMod _ _ _).1
    have h : (N:ℚ) = 3*(t:ℚ)+r := by simp [N]
    fin_cases i <;> norm_num [lastFive,box,test,F,Pzero,Pone,Ptwo,Pthree,Pfour,data5,
      weight,hu,hv,pow_add,h] <;> ring
  rw [e,det_mul_column,weightOne,one_mul]

end Jacob
