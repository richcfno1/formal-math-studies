import Domination

namespace Nullity.Family

open SimpleGraph
open scoped Classical

variable {q : ℕ}

noncomputable def total (z : V q → ℝ) :=
  ∑ i, (z (core i true)+z (core i false))

noncomputable def pair (z : V q → ℝ) (i : Fin q) (a : Bool) :=
  z (outerV i a true)+z (outerV i a false)

theorem innerRow (z : V q → ℝ) (i : Fin q) (a : Bool) :
    (matrix (graph q)).mulVec z (core i a) = total z-z (core i a)+pair z i a := by
  let D (j : Fin q) := z (core j true)+z (core j false)
  let R (x : V q) := matrix (graph q) (core i a) x*z x
  have step (j : Fin q) : (∑ v : Bool × Option Bool, R (j,v)) =
      D j + if i=j then pair z i a - z (core i a) else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases e : i=j
    · subst j
      cases a <;> simp [D,R,Fintype.sum_option,entry,graph,core,pair,outerV]
      ring
    simp [D,R,Fintype.sum_option,entry,graph,core,e]
  change ∑ x, R x=_
  rw [Fintype.sum_prod_type]
  simp_rw [step]
  rw [Finset.sum_add_distrib]
  simp [D,total]
  ring

theorem outerRow (z : V q → ℝ) (i : Fin q) (a u : Bool) :
    (matrix (graph q)).mulVec z (outerV i a u) = z (core i a)+pair z i (!a) := by
  let R (x : V q) := matrix (graph q) (outerV i a u) x*z x
  have step (j : Fin q) : (∑ v : Bool × Option Bool, R (j,v)) =
      if i=j then z (core i a)+pair z i (!a) else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases e : i=j
    · subst j
      cases a <;> simp [R,Fintype.sum_option,entry,graph,core,pair,outerV]
      ring
    simp [R,Fintype.sum_option,entry,graph,outerV,e]
  change ∑ x, R x=_
  rw [Fintype.sum_prod_type]
  simp_rw [step]
  simp

noncomputable abbrev kernel (q : ℕ) := LinearMap.ker (matrix (graph q)).mulVecLin

theorem innerZero (z : kernel q) (i : Fin q) (a : Bool) :
    total z.val-z.val (core i a)+pair z.val i a=0 := by
  rw [← innerRow,← Matrix.mulVecLin_apply,LinearMap.mem_ker.mp z.property]
  rfl

theorem outerZero (z : kernel q) (i : Fin q) (a : Bool) :
    z.val (core i a)+pair z.val i (!a)=0 := by
  rw [← outerRow _ _ _ false,← Matrix.mulVecLin_apply,LinearMap.mem_ker.mp z.property]
  rfl

theorem opposite (z : kernel q) (i : Fin q) :
    z.val (core i true) + z.val (core i false) = total z.val := by
  have u : z.val (core i true)+pair z.val i false=0 := outerZero z i true
  linarith [innerZero z i false]

theorem totalZero (h : 2 ≤ q) (z : kernel q) : total z.val=0 := by
  have u : total z.val=(q:ℝ)*total z.val := by
    calc
      _ = ∑ _i : Fin q, total z.val := Finset.sum_congr rfl fun j _ => opposite z j
      _ = _ := by simp
  have w : (q:ℝ)-1 ≠ 0 := by
    have r : 2 ≤ (q:ℝ) := by exact_mod_cast h
    linarith
  exact (mul_eq_zero.mp (show ((q:ℝ)-1)*total z.val=0 by linarith)).resolve_left w

end Nullity.Family
