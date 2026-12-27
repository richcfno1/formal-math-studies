import Threshold
import Mathlib.Tactic.LinearCombination

/-! Currents on stationary networks. -/
open Finset
noncomputable section
namespace Patch
variable {I : Type*} [Fintype I]

def outflow (w : I → I → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  ∑ j, (w i j * x i - w j i * x j)

structure Balanced (w : I → I → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ w i j
  bal : ∀ i, ∑ j, w i j = ∑ j, w j i

structure Reversible (w : I → I → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ w i j
  symm : ∀ i j, w i j = w j i

variable {w q : I → I → ℝ} {x f : I → ℝ}

theorem balanced_of_rev (hw : Reversible w) : Balanced w :=
  ⟨hw.nn, fun i => sum_congr rfl (fun j _ => hw.symm i j)⟩

theorem conservation (w : I → I → ℝ) (x : I → ℝ) : ∑ i, outflow w x i = 0 := by
  simp only [outflow,sum_sub_distrib]
  rw [sum_comm,sub_self]

def give (f : I → ℝ) (i : I) := max (f i) 0

def takeIn (f : I → ℝ) (i : I) := max (-f i) 0

omit [Fintype I] in
theorem split_net (f : I → ℝ) (i : I) : give f i - takeIn f i = f i := by
  unfold give takeIn
  rcases le_total 0 (f i) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

theorem stationary_test (hw : Balanced w) (x u : I → ℝ) (t : ℝ)
    (hu : ∀ i j, 0 ≤ (u i - u j) * (x i - t)) :
    0 ≤ ∑ i, u i * outflow w x i := by
  have he (i : I) :
      u i * outflow w x i =
        (∑ j, (u i * (w i j * (x i - t)))) - ∑ j, (u i * (w j i * (x j - t))) := by
    simp only [outflow, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, hw.bal i]
    ring
  simp_rw [he]
  rw [sum_sub_distrib, sum_comm (f := fun i j => u i * (w j i * (x j - t))), sub_nonneg]
  refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
  exact sub_nonneg.mp (by
    convert mul_nonneg (hw.nn i j) (hu i j) using 1
    ring)

structure Cuts (x f : I → ℝ) : Prop where
  total : ∑ i, f i = 0
  levels : ∀ t, Required x (takeIn f) univ t ≤ Above x (give f) t

theorem necessary (hw : Balanced w) (x : I → ℝ) : Cuts x (outflow w x) := by
  refine ⟨conservation _ _, ?_⟩
  intro t
  let f := outflow w x
  let u := fun i => if t < x i ∨ (t = x i ∧ f i < 0) then (1:ℝ) else 0
  have hu (i j : I) : 0 ≤ (u i - u j) * (x i - t) := by
    have uj : 0 ≤ u j ∧ u j ≤ 1 := by unfold u; split <;> simp
    rcases lt_trichotomy (x i) t with h|h|h
    · have hi : u i = 0 := by simp [u,h.not_gt,h.ne']
      rw [hi]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr uj.1) (sub_nonpos.mpr h.le)
    · simp [h]
    · have hi : u i = 1 := by simp [u,h]
      rw [hi]
      exact mul_nonneg (sub_nonneg.mpr uj.2) (sub_nonneg.mpr h.le)
  rw [← sub_nonneg]
  unfold Required Above
  rw [← sum_sub_distrib]
  apply le_trans (stationary_test hw x u t hu)
  apply sum_le_sum
  intro i _
  change u i * f i ≤ (if t < x i then give f i else 0) -
    if t ≤ x i then takeIn f i else 0
  rcases lt_trichotomy (x i) t with h|h|h
  · simp [u,h.not_gt,h.ne',h.not_ge]
  · by_cases hn : f i < 0
    · simp [u,h,hn,takeIn,max_eq_left (neg_nonneg.mpr hn.le)]
    · simp [u,h,hn,takeIn,max_eq_right (neg_nonpos.mpr (le_of_not_gt hn))]
  · simp [u,h,h.le,split_net]

theorem cuts_plan (hc : Cuts x f) : ∃ q, Plan x (give f) (takeIn f) q := by
  apply threshold_matching (fun i => le_max_right _ _) (fun i => le_max_right _ _) _ hc.levels
  rw [← sub_eq_zero, ← sum_sub_distrib]
  exact (sum_congr rfl (fun i _ => split_net f i)).trans hc.total

def conduct (x : I → ℝ) (q : I → I → ℝ) (i j : I) :=
  q i j / (x i - x j) + q j i / (x j - x i)

theorem realize {a b : I → ℝ} (hp : Plan x a b q) :
    Reversible (conduct x q) ∧ ∀ i, outflow (conduct x q) x i = a i - b i := by
  have hd (i j : I) : 0 ≤ q i j / (x i - x j) ∧
      q i j / (x i - x j) * (x i - x j) = q i j := by
    rcases (hp.nn i j).eq_or_lt with h|h
    · simp [← h]
    · have hpos := sub_pos.mpr (hp.desc i j h)
      exact ⟨(div_pos h hpos).le,div_mul_cancel₀ _ hpos.ne'⟩
  have hs (i j : I) : conduct x q i j = conduct x q j i := add_comm _ _
  refine ⟨⟨fun i j => add_nonneg (hd i j).1 (hd j i).1,hs⟩,?_⟩
  intro i
  rw [← hp.row i, ← hp.col i, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← hs i j, ← mul_sub]
  unfold conduct
  linear_combination (hd i j).2 - (hd j i).2

theorem realization (x f : I → ℝ) :
    (∃ w, Balanced w ∧ outflow w x = f) ↔ Cuts x f := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact necessary hw x
  · intro hc
    obtain ⟨q,hq⟩ := cuts_plan hc
    obtain ⟨hw,he⟩ := realize hq
    exact ⟨_,balanced_of_rev hw,funext fun i => (he i).trans (split_net f i)⟩

theorem direct_realization (x f : I → ℝ) :
    Cuts x f ↔ ∃ q, Plan x (give f) (takeIn f) q ∧
      Reversible (conduct x q) ∧ outflow (conduct x q) x = f := by
  constructor
  · intro hc
    obtain ⟨q,hq⟩ := cuts_plan hc
    obtain ⟨hw,he⟩ := realize hq
    exact ⟨q,hq,hw,funext fun i => (he i).trans (split_net f i)⟩
  · rintro ⟨q,_,hw,he⟩
    exact (realization x f).mp ⟨_,balanced_of_rev hw,he⟩
end Patch
