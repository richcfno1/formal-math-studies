import Smooth
import RootDefs
import Layer

/-! # Evaluating positive differences on the cube

For increasing functions the differences give a linear expression in
the values at vertices. For decreasing weights restricted to an event,
they measure exactly the weighted pivotal boundary.
-/

namespace Trigger

open Finset
noncomputable section

variable {α : Type} [LinearOrder α]

/-- Sum over opposite endpoints of each edge in direction i. -/
theorem jump_growing {V : Finset α} {i : α} (hi : i ∈ V) (g : Finset α → ℝ)
    (hg : ∀ s ∈ V.powerset, ∀ t ∈ V.powerset, s ⊆ t → g s ≤ g t) :
    jump V g i = ∑ s ∈ V.powerset, if i ∈ s then g s else -g s := by
  have hsplit := law_split (V.erase i) (notMem_erase i V)
    (fun s => if i ∈ s then g s else -g s)
  rw [insert_erase hi] at hsplit
  rw [hsplit]
  unfold jump
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hsub, hn⟩ := subset_erase.mp (mem_powerset.mp hs)
  have h := hg s (mem_powerset.mpr hsub) _ (mem_powerset.mpr (insert_subset hi hsub))
    (subset_insert i s)
  rw [max_eq_left (sub_nonneg.mpr h), ite_eq_right hn, ite_eq_left (mem_insert_self _ _)]
  ring

def onEvent (E : Finset (Finset α)) (w : Finset α → ℝ) (s : Finset α) : ℝ :=
  if s ∈ E then w s else 0

theorem jump_event {V : Finset α} {i : α} (hi : i ∈ V)
    (E : Finset (Finset α)) (w : Finset α → ℝ) (hw : Decr w) :
    jump V (onEvent E w) i =
      ∑ s ∈ V.powerset, if i ∈ pv E s then onEvent E w s else 0 := by
  have hsplit := law_split (V.erase i) (notMem_erase i V)
    (fun s => if i ∈ pv E s then onEvent E w s else 0)
  rw [insert_erase hi] at hsplit
  rw [hsplit]
  unfold jump
  refine sum_congr rfl fun s hs => ?_
  have hn := (subset_erase.mp (mem_powerset.mp hs)).2
  have h := hw.2 s (insert i s) (subset_insert i s)
  by_cases he : s ∈ E
  · by_cases he' : insert i s ∈ E
    · simp [onEvent, pv, hn, he, he', erase_insert hn, max_eq_right (sub_nonpos.mpr h)]
    · simp [onEvent, pv, hn, he, he', erase_insert hn, neg_nonpos.mpr (hw.1 s)]
  · by_cases he' : insert i s ∈ E <;> simp [onEvent, pv, hn, he, he', erase_insert hn, hw.1]

theorem event_sum {V : Finset α} {E : Finset (Finset α)}
    (he : E ⊆ V.powerset) (w : Finset α → ℝ) :
    (∑ s ∈ V.powerset, onEvent E w s) = ∑ s ∈ E, w s := by
  have h : V.powerset.filter (fun s => s ∈ E) = E :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr he)
  simp only [onEvent, ← sum_filter, h]

theorem jump_pivots {V : Finset α} {E : Finset (Finset α)}
    (he : E ⊆ V.powerset) (l : α → ℝ) (w : Finset α → ℝ) (hw : Decr w) :
    (∑ i ∈ V, l i * jump V (onEvent E w) i) =
      ∑ s ∈ E, w s * ∑ i ∈ pv E s, l i := by
  calc
    _ = ∑ i ∈ V, ∑ s ∈ V.powerset,
        l i * (if i ∈ pv E s then onEvent E w s else 0) := by
      refine sum_congr rfl fun i hi => ?_
      rw [jump_event hi E w hw, mul_sum]
    _ = ∑ s ∈ V.powerset, onEvent E w s * ∑ i ∈ pv E s, l i := by
      rw [sum_comm]
      refine sum_congr rfl fun s hs => ?_
      have hp : pv E s ⊆ V := (filter_subset _ _).trans (mem_powerset.mp hs)
      simp only [mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hp,
        ← sum_mul]
      exact mul_comm _ _
    _ = _ := by
      have h : V.powerset.filter (fun s => s ∈ E) = E :=
        filter_mem_eq_inter.trans (inter_eq_right.mpr he)
      simp only [onEvent, ite_mul, zero_mul, ← sum_filter, h]

variable [Fintype α]

theorem score_slice {j : α} {s : Finset α} (hs : s ∈ (univ.erase j).powerset) (l : α → ℝ) :
    score l s = (∑ i ∈ univ.erase j, if i ∈ s then l i else -l i) - l j := by
  have h : (univ.erase j).filter (fun i => i ∈ s) = s :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (mem_powerset.mp hs))
  have e (i : α) : (if i ∈ s then l i else -l i) =
      2 * (if i ∈ s then l i else 0) - l i := by
    split <;> ring
  simp only [score, e, sum_sub_distrib, ← mul_sum, ← sum_filter, h]
  linarith only [sum_erase_add (univ : Finset α) l (mem_univ j)]

theorem jump_score (l : α → ℝ) (j : α) (g : Finset α → ℝ)
    (hg : ∀ s ∈ (univ.erase j).powerset, ∀ t ∈ (univ.erase j).powerset,
      s ⊆ t → g s ≤ g t) :
    (∑ i ∈ univ.erase j, l i * jump (univ.erase j) g i) =
      (∑ s ∈ (univ.erase j).powerset, g s * score l s) +
      l j * (∑ s ∈ (univ.erase j).powerset, g s) := by
  calc
    _ = ∑ i ∈ univ.erase j, ∑ s ∈ (univ.erase j).powerset,
          l i * (if i ∈ s then g s else -g s) := by
      refine sum_congr rfl fun i hi => ?_
      rw [jump_growing hi g hg, mul_sum]
    _ = _ := by
      rw [sum_comm, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s hs => ?_
      rw [score_slice hs, mul_sub, mul_sum, mul_comm (l j), sub_add_cancel]
      refine sum_congr rfl fun i _ => ?_
      split <;> ring

/-- The upper-set tests imply a boundary estimate for any decreasing
nonnegative weight, with the coefficient of the missing point. -/
theorem root_boundary {C : Finset α → Finset α} {l : α → ℝ}
    (h : ClosedMap C) (hl : ∀ i, 0 ≤ l i) (ht : Tests C l)
    (j : α) (w : Finset α → ℝ) (hw : Decr w) :
    l j * (∑ t ∈ event C j, w t) ≤
      ∑ t ∈ event C j, w t * ∑ i ∈ pv (event C j) t, l i := by
  let V := univ.erase j
  let E := event C j
  have he : E ⊆ V.powerset := filter_subset _ _
  have hu : upperOn V E := by
    intro s hs t ht hst
    exact mem_filter.mpr ⟨ht, h.2.1 _ _ hst (mem_filter.mp hs).2⟩
  have hn : ∀ s ∈ V.powerset, 0 ≤ onEvent E w s := by
    intro s _
    unfold onEvent
    split
    · exact hw.1 s
    · exact le_rfl
  have hs : ∀ s ∈ V.powerset, s ∉ E → onEvent E w s = 0 :=
    fun _ _ h => ite_eq_right h
  obtain ⟨g, gn, gs, hg, gm, gj⟩ := smooth V E (onEvent E w) hu hn hs
  have hscore := layer_bound V E g (score l) gn gs hg (ht j)
  calc
    _ = l j * (∑ s ∈ V.powerset, g s) := by rw [gm, event_sum he]
    _ ≤ ∑ i ∈ V, l i * jump V g i := by
      rw [jump_score l j g hg]
      exact le_add_of_nonneg_left hscore
    _ ≤ ∑ i ∈ V, l i * jump V (onEvent E w) i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (gj i hi) (hl i)
    _ = _ := jump_pivots he l w hw

end
end Trigger
