import Envelope

/-! At a welfare extremum, changing the voter weights makes every incumbent
and a chosen challenger have exactly the same approval total. -/

namespace Approval
open Finset
noncomputable section
variable {C V : Type} [DecidableEq C] [Fintype V]

structure Extremal (A : V → Finset C) (W U : Finset C) (r d : ℕ) : Prop where
  shape : Shape W U r d
  dist : 0 < d
  size : 2 ≤ d+r
  stable : Stable harm A W
  positive : 0 < welfare A U
  tight : welfare A W = profile harm r d * welfare A U

def fans (A : V → Finset C) (i : C) : Finset V := univ.filter fun v => i ∈ A v

def weight (A : V → Finset C) (W : Finset C) (j : C) (v : V) : ℝ :=
  if j ∈ A v then harm (count W (A v)) else 1

def mass (A : V → Finset C) (W : Finset C) (j : C) : ℝ :=
  ∑ v ∈ fans A j, weight A W j v

variable {A : V → Finset C} {W U : Finset C} {i j : C} {r d : ℕ}

theorem mem_fans {v : V} : v ∈ fans A i ↔ i ∈ A v := by simp [fans]

omit [Fintype V] in
theorem weight_pos (A : V → Finset C) (W : Finset C) (j : C) (v : V) :
    0 < weight A W j v := by
  unfold weight harm
  split <;> positivity

theorem Extremal.test (e : Extremal A W U r d) (v : V) :
    ExactBallot harm r d (count W (A v)) (count (W ∩ U) (A v)) (count (U \ W) (A v)) :=
  ((equality_iff e.shape harm_regular e.dist
    (harmonic_nontrivial e.dist e.size) e.stable).mp e.tight).1 v

theorem Extremal.nonfan (e : Extremal A W U r d) (hj : j ∈ U \ W)
    {v : V} (hv : j ∉ A v) : count W (A v) ≤ 1 := by
  have hz : count (U \ W) (A v) ≠ d := by
    intro he
    have h := eq_of_subset_of_card_le (inter_subset_left (s₁ := U \ W) (s₂ := A v))
      (e.shape.right.trans he.symm).le
    exact hv (mem_inter.mp (h.symm ▸ hj)).2
  rcases (e.test v).1.resolve_left hz with h | h
  · omega
  · rw [harm, div_eq_iff (by positivity : ((count W (A v) - 1 : ℕ) : ℝ) + 1 ≠ 0),
        one_mul] at h
    have : ((count W (A v) - 1 : ℕ) : ℝ) = 0 := by linarith
    exact Nat.sub_eq_zero_iff_le.mp (Nat.cast_eq_zero.mp this)

theorem Extremal.fan (e : Extremal A W U r d) (hj : j ∈ U \ W)
    {v : V} (hv : j ∈ A v) :
    0 < count W (A v) ∧ count W (A v) < W.card ∧
    Crossing r d (count W (A v)) ∧
    count (W ∩ U) (A v) = min r (count W (A v)) := by
  have hz : count (U \ W) (A v) ≠ 0 :=
    (card_pos.mpr ⟨j, mem_inter.mpr ⟨hj,hv⟩⟩).ne'
  have h := (e.test v).2.1.resolve_left hz
  have ht := h.trans_lt (harmonic_nontrivial e.dist e.size)
  have hs := (e.shape.limits (A v)).1
  have hp : count W (A v) ≠ 0 := by
    intro he
    rw [he, harmonic_piece e.dist, div_lt_iff₀ (Nat.cast_pos.mpr (base_pos e.dist r 0))] at ht
    simp [top, base] at ht
  have hl : count W (A v) < d+r := by
    by_contra! hh
    rw [le_antisymm hs hh, harmonic_piece e.dist,
      div_lt_iff₀ (Nat.cast_pos.mpr (base_pos e.dist r _)), one_mul, Nat.cast_lt] at ht
    simp [top, base] at ht
  refine ⟨Nat.pos_of_ne_zero hp, hl.trans_eq e.shape.1.symm,
    (minimizer_iff e.dist hs).mp h, ?_⟩
  apply ((e.test v).2.2.resolve_left hz).resolve_left
  intro he
  rw [harm, div_eq_iff (by positivity : (count W (A v) : ℝ) + 1 ≠ 0), one_mul] at he
  exact hp (Nat.cast_eq_zero.mp (by linarith : (count W (A v) : ℝ) = 0))

theorem Extremal.equal_mass (e : Extremal A W U r d) (hj : j ∈ U \ W) (hi : i ∈ W) :
    ∑ v ∈ fans A i, weight A W j v = mass A W j := by
  have hs := ((equality_iff e.shape harm_regular e.dist
    (harmonic_nontrivial e.dist e.size) e.stable).mp e.tight).2 j hj i hi
  have hg (v : V) : gain harm W (A v) i j =
      (if j ∈ A v then weight A W j v else 0) - (if i ∈ A v then weight A W j v else 0) := by
    rw [gain_eq hi (mem_sdiff.mp hj).2]
    by_cases hv : j ∈ A v
    · by_cases h : i ∈ A v <;> simp [weight, hv, h]
    · have h := Nat.sub_eq_zero_of_le (e.nonfan hj hv)
      by_cases hi' : i ∈ A v <;> simp [weight, hv, hi', h, harm]
  have hz : ∑ v, gain harm W (A v) i j = 0 := by
    unfold gain
    rw [sum_sub_distrib, ← score, ← score, hs, sub_self]
  simp_rw [hg] at hz
  rw [sum_sub_distrib, sub_eq_zero] at hz
  rw [mass, fans, fans, sum_filter, sum_filter]
  exact hz.symm

end
end Approval
