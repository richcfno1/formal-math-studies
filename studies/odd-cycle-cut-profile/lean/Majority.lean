import Cuts
import Scalar

/-!
# From a failed majority constraint to a global loss

Any choice of minority colors agrees across some cyclic join. The two
other joins incident with that pair pay the two minority penalties.
-/

namespace OddCut

open Finset
noncomputable section

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ} {d : ℝ} {a : V → I}

theorem block_data (h : RingModel w A a d) (hd : 0 ≤ low d)
    (b : V → Bool) (i : I) (t : Bool) :
    Block (low d) (size w a i) (size w a (nx i))
      (slack (size w a) d i) (slack (size w a) d (nx i))
      (mass w (piece a b i t)) (mass w (piece a b (nx i) t)) (arc w A a b i) := by
  have row (u : Bool) := piece_link h b u (near_next i)
  have col (u : Bool) := piece_link h b u ((near_rev _ _).mp (near_next i))
  have he := joint_pieces w A a b i (nx i) t
  have h1 := col t
  have h2 := col (!t)
  rw [link_rev w h.kernel.symm] at h1 h2
  have h3 := row t
  have h4 := row (!t)
  have hi := piece_sum w a b i t
  have hj := piece_sum w a b (nx i) t
  have hz := mass_nonneg h.prob (piece a b i (!t))
  have hz' := mass_nonneg h.prob (piece a b (nx i) (!t))
  refine ⟨hd,slack_nonneg h _,slack_nonneg h _,(adjacent_slack h i).1,
    (adjacent_slack h i).2,mass_nonneg h.prob _,by linarith,
    mass_nonneg h.prob _,by linarith,?_,?_,?_,?_⟩
  all_goals
    unfold arc
    rw [he, ← hi, ← hj]
    linarith

theorem minority_choice (w : V → ℝ) (a : V → I) (b : V → Bool) (i : I) :
    ∃ t, 2 * mass w (piece a b i t) ≤ size w a i := by
  have h := piece_sum w a b i true
  change mass w (piece a b i true) + mass w (piece a b i false) = _ at h
  by_cases ht : 2 * mass w (piece a b i true) ≤ size w a i
  · exact ⟨true, ht⟩
  · exact ⟨false, by linarith⟩

/-- The same adjacent pair works for both bounds. -/
theorem adjacent_witness (h : RingModel w A a d) (hd : 0 ≤ low d) (b : V → Bool) :
    ∃ i, low d ^ 2 + low d * size w a i ≤ 2 * loss w A b ∧
      low d ^ 2 + low d * size w a (nx i) ≤ 2 * loss w A b := by
  choose t ht using minority_choice w a b
  obtain ⟨i,hi⟩ := odd_conflict t
  have hnext := ht (nx i)
  rw [← hi] at hnext
  have hm := block_data h hd b i (t i)
  obtain ⟨hx,hy⟩ := conflict_bound hm (ht i) hnext
  have hprev := flip (block_data h hd b (pv i) (t i))
  rw [nx_pv] at hprev
  have hleft := minority_bound hprev (ht i)
  have hright := minority_bound (block_data h hd b (nx i) (t i)) hnext
  refine ⟨i, ?_, ?_⟩
  all_goals
    rw [loss_eq h, around _ i]
    linarith [arc_nonneg h b (nx (nx i)), arc_nonneg h b (pv (pv i))]

theorem model_lower (h : RingModel w A a d) (hd : 0 ≤ low d) (b : V → Bool) :
    low d ^ 2 ≤ loss w A b := by
  obtain ⟨i,hi,_⟩ := adjacent_witness h hd b
  linarith [mul_le_mul_of_nonneg_left (mass_large h i) hd]

theorem lower (h : Dense w A d) (ht : 3 < 8*d) (b : V → Bool) :
    (3*d-1)^2 ≤ loss w A b := by
  obtain ⟨_, ha⟩ := extend h ht
  exact model_lower ha (by unfold low; linarith) b

end
end OddCut
