import Runs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! An exact primitive on a single edge, including a crossing outside the edge. -/
open Finset
open intervalIntegral
noncomputable section
namespace Robust

def tent (a b h x : ℝ) := min (a+x) (b+h-x)

theorem tent_cont (a b h : ℝ) : Continuous (tent a b h) :=
  (continuous_const.add continuous_id).min (continuous_const.sub continuous_id)

theorem tent_lip (a b h x y : ℝ) : tent a b h x - tent a b h y ≤ |x-y| := by
  unfold tent
  rcases le_total (a+y) (b+h-y) with e | e
  · rw [min_eq_left e]
    linarith only [min_le_left (a+x) (b+h-x), le_abs_self (x-y)]
  · rw [min_eq_right e]
    linarith only [min_le_right (a+x) (b+h-x), neg_le_abs (x-y)]

def primitive (a b h x : ℝ) := (a+x)^2/2 - max (a+2*x-b-h) 0 ^ 2 / 4

theorem integral_left (a b h u v : ℝ) (hu : u ≤ v) (hv : a+2*v ≤ b+h) :
    (∫ x in u..v, tent a b h x) = primitive a b h v - primitive a b h u := by
  have he : Set.EqOn (tent a b h) (fun x => a+x) (Set.uIcc u v) := by
    rw [Set.uIcc_of_le hu]
    intro x hx
    exact min_eq_left (by linarith [hx.2])
  rw [integral_congr he, integral_add (intervalIntegrable_const)
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _), integral_const, integral_id]
  unfold primitive
  rw [max_eq_right (show a+2*v-b-h ≤ 0 by linarith),
    max_eq_right (show a+2*u-b-h ≤ 0 by linarith), smul_eq_mul]
  ring

theorem integral_right (a b h u v : ℝ) (hu : u ≤ v) (hv : b+h ≤ a+2*u) :
    (∫ x in u..v, tent a b h x) = primitive a b h v - primitive a b h u := by
  have he : Set.EqOn (tent a b h) (fun x => b+h-x) (Set.uIcc u v) := by
    rw [Set.uIcc_of_le hu]
    intro x hx
    exact min_eq_right (by linarith [hx.1])
  rw [integral_congr he, integral_sub (intervalIntegrable_const)
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _), integral_const, integral_id]
  unfold primitive
  rw [max_eq_left (show 0 ≤ a+2*v-b-h by linarith),
    max_eq_left (show 0 ≤ a+2*u-b-h by linarith), smul_eq_mul]
  ring

def potential (a b : ℝ) := a^2 - max (a-b) 0 ^ 2

theorem tent_eval (a b h : ℝ) (hh : 0 ≤ h) :
    4 * (∫ x in (0 : ℝ)..h, tent a b h x) =
      h^2 + 2*h*a + potential (a+h) b - potential a (b+h) := by
  have he : (∫ x in (0 : ℝ)..h, tent a b h x) =
      primitive a b h h - primitive a b h 0 := by
    by_cases hl : a+2*h ≤ b+h
    · exact integral_left a b h _ _ hh hl
    by_cases hr : b+h ≤ a+2*0
    · exact integral_right a b h _ _ hh hr
    let c := (b+h-a)/2
    have hc : a+2*c = b+h := by unfold c; ring
    have hint := (tent_cont a b h).intervalIntegrable (μ := MeasureTheory.volume)
    rw [← integral_add_adjacent_intervals (hint 0 c) (hint c h),
      integral_left a b h 0 c (by linarith) hc.le, integral_right a b h c h (by linarith) hc.ge]
    ring
  rw [he]
  unfold primitive potential
  rw [show a+2*h-b-h = a+h-b by ring, show a+2*0-b-h = a-(b+h) by ring]
  ring

end Robust
