import Stencil
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

noncomputable section
namespace Lump
open Finset

abbrev Vec := ℝ × ℝ
abbrev Site := Fin 5

def dot (x y : Vec) := x.1*y.1 + x.2*y.2

def hide (x : Vec) : Site → ℝ
  | 0 => x.1
  | 1 => -x.1
  | 2 => x.2
  | 3 => -x.2
  | 4 => 0

def mark (i : Site) := decide (i = 4)

def shape (i : Site) : ℝ := if i = 4 then -4 else 1

def pairVec (s : ℝ) (x y : Vec) : Vec :=
  (blend s x.1 y.1, blend s x.2 y.2)

theorem hide_sum (x : Vec) : ∑ i, hide x i = 0 := by
  simp [Site, Fin.sum_univ_succ, hide]

theorem shape_sum : ∑ i, shape i = 0 := by
  norm_num [Site, Fin.sum_univ_succ, shape]

theorem hide_blend (s : ℝ) (x y : Vec) (i : Site) :
    hide (pairVec s x y) i = blend s (hide x i) (hide y i) := by
  fin_cases i <;> simp [hide, pairVec, blend] <;> ring

theorem dot_blend (s t : ℝ) (x y : Vec) :
    dot (pairVec (-s) x y) (pairVec t x y) = sample (dot x x) (dot x y) (dot y y) s t := by
  unfold pairVec dot blend sample
  ring

def perturb (x y : Vec) (i j : Site) := hide x i * shape j + shape i * hide y j

def entry (r : ℝ) (x y : Vec) (i j : Site) := 1/5 + r * perturb x y i j

def Interior (r : ℝ) (x y : Vec) := ∀ i j, 0 < entry r x y i j

theorem stochastic (r : ℝ) (x y : Vec) (i : Site) : ∑ j, entry r x y i j = 1 := by
  simp only [entry, perturb, sum_add_distrib, ← mul_sum, shape_sum, hide_sum]
  norm_num [Site]

theorem transpose (r : ℝ) (x y : Vec) (i j : Site) :
    entry r x y i j = entry r y x j i := by
  unfold entry perturb
  ring

def model {r : ℝ} {x y : Vec} (h : Interior r x y) : Chain Site where
  μ _ := 1/5
  bit := mark
  p := entry r x y
  q := entry r y x
  pos _ := by norm_num
  total := by norm_num [Site]
  onto b := by cases b; exact ⟨0,rfl⟩; exact ⟨4,rfl⟩
  nonneg i j := (h i j).le
  row := stochastic _ _ _
  back := stochastic _ _ _
  balance i j := by rw [transpose]

theorem small (x y z w : Vec) :
    ∃ r : ℝ, 0 < r ∧ Interior r x y ∧ Interior r z w := by
  let g (i j : Site) := |perturb x y i j| + |perturb z w i j|
  let u := ∑ i, ∑ j, g i j
  have hn (i j : Site) : 0 ≤ g i j := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hp : 0 < 1 + u := add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun i _ => sum_nonneg fun j _ => hn i j)
  have bound (i j : Site) : g i j ≤ u := by
    apply le_trans (single_le_sum (f := g i) (fun j _ => hn i j) (mem_univ j))
    exact single_le_sum (fun k _ => sum_nonneg fun l _ => hn k l) (mem_univ i)
  let r := 1/(5*(1+u))
  have hr : 0 < r := by unfold r; positivity
  have e : r*(1+u) = 1/5 := by unfold r; field_simp
  have f (a : ℝ) (ha : |a| ≤ u) : 0 < 1/5 + r*a := by
    rw [← e, ← mul_add]
    exact mul_pos hr (by linarith [neg_le_abs a])
  refine ⟨r, hr, ?_, ?_⟩
  · intro i j
    exact f _ (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (bound i j))
  · intro i j
    exact f _ (le_trans (le_add_of_nonneg_left (abs_nonneg _)) (bound i j))


variable {r : ℝ} {x y : Vec} (h : Interior r x y)

theorem switched (s : ℝ) (i j : Site) :
    kernel (model h) s i j = entry r (pairVec s x y) (pairVec (-s) x y) i j := by
  change blend s (entry r x y i j) (entry r y x i j) = _
  unfold entry perturb
  rw [hide_blend, hide_blend]
  unfold blend
  ring

theorem signal (s : ℝ) (i : Site) :
    hit (model h) s i = 1/5 - 4*r*hide (pairVec s x y) i := by
  unfold hit
  rw [sum_eq_single 4]
  · rw [switched]
    change entry _ _ _ _ _ * 1 = _
    simp [entry, perturb, shape, hide]
    ring
  · intro j _ hj
    simp [gate, model, mark, hj]
  · simp

theorem flat (s : ℝ) (b : Bool) :
    mean (model h) b (hit (model h) s) = 1/5 := by
  unfold mean
  apply (div_eq_iff (mass_pos _ _).ne').mpr
  simp_rw [signal]
  cases b <;> norm_num [Site, mass, gate, model, mark, Fin.sum_univ_succ, hide]
  ring

theorem hidden (s : ℝ) (i : Site) :
    residual (model h) s i = -(4*r)*hide (pairVec s x y) i := by
  rw [residual, flat, signal]
  ring

def factor (r : ℝ) := 32/5 * r^2

def profile (x y : Vec) (s t : ℝ) := sample (dot x x) (dot x y) (dot y y) s t

theorem model_defect (s t : ℝ) :
    defect (model h) s t = factor r * profile x y s t := by
  rw [observable, gram, profile, ← dot_blend]
  simp_rw [hidden]
  simp [model, Site, Fin.sum_univ_succ, hide, factor, dot]
  ring

theorem model_energy : energy (model h) = factor r * dot x x := by
  have e := model_defect h (-1) 1
  rw [observable, neg_neg] at e
  rw [energy, e, profile, sample]
  ring


end Lump
