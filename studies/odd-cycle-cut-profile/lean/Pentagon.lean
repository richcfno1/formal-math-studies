import Measure

/-! Indices in cyclic order. Every identity here has exactly five positions. -/

namespace OddCut

open Finset

abbrev I := Fin 5
def nx (i : I) : I := i + 1
def pv (i : I) : I := i + 4
def Near (i j : I) : Prop := j = nx i ∨ j = pv i

instance (i j : I) : Decidable (Near i j) := by unfold Near; infer_instance

@[simp] theorem nx_pv : ∀ i, nx (pv i) = i := by decide
@[simp] theorem pv_nx : ∀ i, pv (nx i) = i := by decide
theorem near_rev : ∀ i j, Near i j ↔ Near j i := by decide
theorem near_next (i : I) : Near i (nx i) := Or.inl rfl
theorem near_prev (i : I) : Near i (pv i) := Or.inr rfl
theorem no_common : ∀ i j k, Near i j → Near j k → Near i k → False := by decide
theorem far_common : ∀ i j, ¬ Near i j → ∃ k, Near i k ∧ Near j k := by decide
theorem near_unique : ∀ i j, Near j (nx i) → Near j (pv i) → j = i := by decide
theorem five_places : ∀ i j, j = i ∨ j = nx i ∨ j = pv i ∨
    j = nx (nx i) ∨ j = pv (pv i) := by decide
theorem next_ne_prev : ∀ i, nx i ≠ pv i := by decide
theorem opposite_edge : ∀ i, Near (nx (nx i)) (pv (pv i)) := by decide
theorem next_three : ∀ i, nx (nx (nx i)) = pv (pv i) := by decide
theorem prev_three : ∀ i, pv (pv (pv i)) = nx (nx i) := by decide

theorem five_sum (f : I → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_four]
  change f 0 + (f 1 + f 2 + f 3 + f 4) = _
  ring

theorem around (f : I → ℝ) (i : I) :
    ∑ j, f j = f i + f (nx i) + f (pv i) + f (nx (nx i)) + f (pv (pv i)) := by
  rw [five_sum]
  fin_cases i <;> norm_num [nx, pv] <;> ring

theorem shift_sum (f : I → ℝ) : ∑ i, f (nx i) = ∑ i, f i := by
  rw [five_sum, five_sum]
  change f 1 + f 2 + f 3 + f 4 + f 0 = _
  ring

theorem odd_conflict (b : I → Bool) : ∃ i, b i = b (nx i) := by
  by_contra! h
  have : ∀ a b c d e : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
    intro a b c d e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  exact this (b 0) (b 1) (b 2) (b 3) (b 4) (h 0) (h 1) (h 2) (h 3) (h 4)

/-- The partition whose only monochromatic join is the one from i to nx i. -/
def seam (i k : I) : Bool := decide (k = pv i ∨ k = nx (nx i))

theorem seam_unique : ∀ i k, seam i k = seam i (nx k) ↔ k = i := by decide

end OddCut
