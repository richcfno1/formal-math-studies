import Mutation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-! Counts of one- and two-root forests in one realization of the random map. -/
namespace Kemeny
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def pairs (f : V → V) : ℝ :=
  ∑ i, ∑ j, if i ≠ j ∧ Hits f {i, j} then (1 : ℝ) else 0

def oneMass (P : V → V → ℝ) : ℝ :=
  ∑ f : V → V, wt P f * (roots f).card

def twoMass (P : V → V → ℝ) : ℝ :=
  ∑ f : V → V, wt P f * pairs f

/-- Twice the excess over the global minimum, in ordered forest counts.
Results involving division assume positive tree mass. -/
def excess (P : V → V → ℝ) : ℝ :=
  twoMass P / oneMass P - (Fintype.card V - 1 : ℝ)

/-- Contribution of one mapping, centered at a candidate excess. -/
def cost (x : ℝ) (f : V → V) : ℝ :=
  pairs f - ((Fintype.card V : ℝ) - 1 + x) * (roots f).card

theorem hit_pair_of_root {f : V → V} {i j : V} (h : i ∈ roots f ∨ j ∈ roots f) :
    Hits f {i, j} := by
  intro T ht hc
  rcases h with hi | hj
  · exact ⟨i, root_closed_iff.mp hi T ht hc, by simp⟩
  · exact ⟨j, root_closed_iff.mp hj T ht hc, by simp⟩

theorem hit_pair_iff {f : V → V} (hr : (roots f).Nonempty) (i j : V) :
    Hits f {i, j} ↔ i ∈ roots f ∨ j ∈ roots f := by
  refine ⟨fun h => ?_, hit_pair_of_root⟩
  obtain ⟨x,hx,hij⟩ := h _ hr fun y hy => root_closed_iff.mpr fun T ht hc =>
    hc y (root_closed_iff.mp hy T ht hc)
  simp only [mem_insert, mem_singleton] at hij
  rcases hij with rfl | rfl
  · exact Or.inl hx
  · exact Or.inr hx

theorem pairs_eq {f : V → V} (hr : (roots f).Nonempty) :
    pairs f = (roots f).card * (2 * (Fintype.card V : ℝ) - (roots f).card - 1) := by
  let n : ℝ := Fintype.card V
  let r : ℝ := (roots f).card
  calc
    pairs f = ∑ i, ((if i ∈ roots f then n - 1 - r else 0) + r) := by
      unfold pairs
      refine sum_congr rfl fun i _ => ?_
      simp only [hit_pair_iff hr]
      by_cases hi : i ∈ roots f
      · simp only [hi, true_or, and_true, ite_true]
        rw [← sum_filter, show univ.filter (fun j => i ≠ j) = univ.erase i by
          ext j; simp [ne_comm]]
        simp [n, card_erase_of_mem, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩ : 1 ≤ Fintype.card V)]
      · have hh (j : V) : i ≠ j ∧ (i ∈ roots f ∨ j ∈ roots f) ↔ j ∈ roots f :=
          ⟨fun h => h.2.resolve_left hi, fun hj => ⟨fun e => hi (e ▸ hj), Or.inr hj⟩⟩
        simp only [hh]
        simp [hi, r]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, show univ.filter (· ∈ roots f) = roots f by ext; simp]
      simp [n, r]
      ring

theorem cost_bound (x : ℝ) (f : V → V) :
    (roots f).card * ((Fintype.card V : ℝ) - (roots f).card - x) ≤ cost x f := by
  unfold cost
  by_cases hr : (roots f).Nonempty
  · rw [pairs_eq hr]; exact le_of_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp hr]
    simp only [card_empty, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp

omit [DecidableEq V] in
theorem wt_nonneg {P : V → V → ℝ} (hp : Law P) (f : V → V) : 0 ≤ wt P f :=
  prod_nonneg fun i _ => hp.1 i _

theorem total_cost {P : V → V → ℝ} (hd : 0 < oneMass P) :
    ∑ f : V → V, wt P f * cost (excess P) f = 0 := by
  simp only [cost, mul_sub, sum_sub_distrib]
  have pull (f : V → V) : wt P f * ((↑(Fintype.card V) - 1 + excess P) * (roots f).card) =
      (↑(Fintype.card V) - 1 + excess P) * (wt P f * (roots f).card) := mul_left_comm ..
  simp_rw [pull]
  rw [← mul_sum, ← oneMass, ← twoMass, excess]
  have := div_mul_cancel₀ (twoMass P) hd.ne'
  linarith

theorem excess_nonneg {P : V → V → ℝ} (hp : Law P) (hd : 0 < oneMass P) :
    0 ≤ excess P := by
  rw [excess, sub_nonneg, le_div_iff₀ hd, oneMass, mul_sum]
  refine sum_le_sum fun f _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg hp _)
  have hb := cost_bound 0 f
  have hc : ((roots f).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  unfold cost at hb
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (roots f).card) (sub_nonneg.mpr hc)]

end
end Kemeny
