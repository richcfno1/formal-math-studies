import Upper
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

open Finset
namespace Canyon

noncomputable def quart (x : ℝ) := x^4-x^3-x^2+x-1

theorem quart_fact (x : ℝ) : quart x + 1 = x*(x+1)*(x-1)^2 := by unfold quart; ring

theorem quart_exists : ∃ x ∈ Set.Icc (1.51287639:ℝ) 1.51287640, quart x=0 := by
  have h : Continuous quart := by unfold quart; fun_prop
  exact intermediate_value_Icc (by norm_num : (1.51287639:ℝ) ≤ 1.51287640)
    h.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num [quart],by norm_num [quart]⟩)

noncomputable def beta : ℝ := Classical.choose quart_exists
theorem root_interval : 1.51287639 ≤ beta ∧ beta ≤ 1.51287640 :=
  (Classical.choose_spec quart_exists).1
theorem root_eq : quart beta = 0 := (Classical.choose_spec quart_exists).2

theorem root_unique (x : ℝ) (hx : 0 < x) (h : quart x = 0) : x = beta := by
  have t : 1 < beta := by linarith [root_interval.1]
  have u : 1 < x := by
    by_contra! k
    have e : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
    have v : x*(1-x)*(1-x^2) ≤ 1/4 :=
      le_trans (mul_le_of_le_one_right (by nlinarith) (by nlinarith [sq_nonneg x])) e
    unfold quart at h
    nlinarith
  have r : StrictMonoOn quart (Set.Ioi 1) := by
    intro a ha b hb e
    replace ha : 1 < a := ha
    replace hb : 1 < b := hb
    suffices quart a+1 < quart b+1 by linarith
    rw [quart_fact,quart_fact]
    have p : 0 < a-1 := by linarith
    gcongr
  exact r.injOn u t (h.trans root_eq.symm)

noncomputable def s : ℝ := beta-1
noncomputable def t : ℝ := beta^2-beta-1
noncomputable def r : ℝ := beta^3-beta^2-beta+1
noncomputable def den : ℝ := beta^3 + s*beta^2 + t*beta + r
noncomputable def alpha : ℝ := 4*(s+r) / den

theorem coeffs : beta*s = t+1 ∧ beta*t = r-1 ∧ beta*r = 1 := by
  have h := root_eq
  unfold quart at h
  unfold s t r
  exact ⟨by ring,by ring,by linarith⟩

theorem beta_bounds : 1.5 < beta ∧ beta < 1.52 :=
  ⟨by linarith [root_interval.1],by linarith [root_interval.2]⟩

theorem coarse : 0 < s ∧ s < 0.52 ∧ -0.25 ≤ t ∧ t < 0 ∧ 0 < r ∧ r < 0.67 := by
  obtain ⟨u,v⟩ := beta_bounds
  have k := coeffs.2.2
  unfold s t
  refine ⟨by linarith,by linarith,?_,?_,?_,?_⟩ <;> nlinarith

theorem decimal_bounds : 0 < den ∧ 0.94695 < alpha ∧ alpha < 0.94696 := by
  obtain ⟨u,v⟩ := root_interval
  have q2 : 1.51287639^2 ≤ beta^2 ∧ beta^2 ≤ 1.51287640^2 := by constructor <;> gcongr
  have q3 : 1.51287639^3 ≤ beta^3 ∧ beta^3 ≤ 1.51287640^3 := by constructor <;> gcongr
  have hd : 0 < den := by unfold den s t r; linarith
  refine ⟨hd,?_⟩
  unfold alpha
  rw [lt_div_iff₀ hd,div_lt_iff₀ hd]
  unfold den s t r
  constructor <;> linarith

noncomputable def phi : ℝ := (1+Real.sqrt 5)/2
noncomputable def gold : ℝ := (10-2*Real.sqrt 5)/5
theorem golden : phi^2 = phi+1 ∧ 1.6 < phi ∧ phi < 2 ∧ 1 < gold ∧ gold < 2 ∧
    gold * (2*phi-1) = 4*(phi-1) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have u := Real.sqrt_nonneg 5
  unfold phi gold
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

end Canyon
