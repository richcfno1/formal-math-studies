import Boundary
import Thinning
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The derivative on a weighted ray

In the reciprocal coordinate only the first layer contributes to the
derivative at a boundary point. Its sign follows from strict positivity
after deleting any vertex.
-/

open Finset Filter Topology
noncomputable section
namespace Shearer

theorem reciprocal_derivative (a : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    HasDerivAt (fun t : ℂ => ∑ k ∈ range (n+1), (1/t - 1)^k * a k) (-a 1) 1 := by
  have h : HasDerivAt (fun t : ℂ => 1/t - 1) (-1) 1 := by
    simpa only [one_div, one_pow, inv_one] using
      (hasDerivAt_inv (one_ne_zero : (1 : ℂ) ≠ 0)).sub_const 1
  have hs (k : ℕ) : HasDerivAt (fun t : ℂ => (1/t - 1)^k * a k)
      (if k = 1 then -a k else 0) 1 := by
    apply ((h.fun_pow k).mul_const (a k)).congr_deriv
    match k with
    | 0 => simp
    | 1 => simp
    | k+2 => simp
  refine (HasDerivAt.fun_sum (u := range (n+1)) (fun k _ => hs k)).congr_deriv ?_
  rw [sum_ite_eq', ite_eq_left (mem_range.mpr (Nat.succ_lt_succ hn))]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → ℝ}

theorem boundary_nonempty (hb : Boundary G p) : (univ : Finset V).Nonempty := by
  apply Finset.ne_empty_iff_nonempty.mp
  intro he
  have h := hb.2.1
  rw [he, Z_empty] at h
  exact one_ne_zero h

variable [DecidableEq V]

theorem ray_derivative (hb : Boundary G p) :
    HasDerivAt (fun t : ℂ => Z G (ray p t) univ) (-(mass (Z G p) univ 1 : ℂ)) 1 := by
  have h := reciprocal_derivative (fun k => (mass (Z G p) univ k : ℂ))
    (card_pos.mpr (boundary_nonempty hb))
  have hd := (hasDerivAt_pow (univ : Finset V).card (1 : ℂ)).fun_mul h
  refine (hd.congr_of_eventuallyEq (f₁ := fun t : ℂ => Z G (ray p t) univ) ?_).congr_deriv ?_
  · exact (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)).mono fun t ht =>
      thinning G p univ t ht
  · rw [sum_range_succ', mass_zero, hb.2.1]
    simp

theorem ray_simple (hb : Boundary G p) :
    Z G (ray p 1) univ = 0 ∧ deriv (fun t : ℂ => Z G (ray p t) univ) 1 ≠ 0 := by
  constructor
  · rw [thinning G p univ 1 one_ne_zero, sum_range_succ', mass_zero, hb.2.1]
    simp
  · have hm : 0 < mass (Z G p) univ 1 := by
      rw [mass_one]
      exact sum_pos (fun i _ => boundary_interior hb i _ Subset.rfl) (boundary_nonempty hb)
    rw [(ray_derivative hb).deriv]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hm.ne')

end Shearer
