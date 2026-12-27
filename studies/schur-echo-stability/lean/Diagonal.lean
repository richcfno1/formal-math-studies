import Quadratic

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}
open Filter Topology
variable {f g l : ℝ → ℕ → ℝ}

theorem pulse_below (p : ℕ → ℝ) (hi : i ≤ k) (hj : j ≤ k) :
    row (pulse k) p j i = 0 := by
  apply sum_eq_zero
  intro l hl
  have he : lag l i ≤ k := lag_bound (by have := mem_range.mp hl; omega) hi
  simp [pulse,show lag l i ≠ k+1 by omega]

theorem lower_triangular (R : ℕ → ℝ) (h : j < k) : K R j k = 0 := by
  have he : form (pulse k) (P R (j+1)) (Q R j) (j+1) j = 0 := by
    apply sum_eq_zero
    intro l hl
    rw [pulse_below _ (by have := mem_range.mp hl; omega) h.le,mul_zero]
  rw [K,cost,he,zero_div]

theorem diagonal_entry (R : ℕ → ℝ) (j : ℕ) : K R j j = 1 / D R j := by
  have hr : row (pulse j) (Q R j) j (j+1) = 1 := by
    unfold row
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [initial,pulse,lag]
    · intro l hl hn
      have := mem_range.mp hl
      have hne : lag l (j+1) ≠ j+1 := by unfold lag; omega
      simp [pulse,hne]
  unfold K cost form
  rw [sum_eq_single_of_mem (j+1) (mem_range.mpr (by omega))]
  · rw [hr,leading,one_mul]
  · intro l hl hn
    rw [pulse_below _ (by have := mem_range.mp hl; omega) le_rfl,mul_zero]

def flat (i : ℕ) : ℝ := if i = 0 then 0 else 1

theorem flat_weights : Weights flat := by
  refine ⟨rfl,fun i => ?_⟩
  unfold flat
  split <;> norm_num

def mass (p : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), p i

theorem flat_row (p : ℕ → ℝ) (hi : i ≤ n) :
    row flat p n i = mass p n - p i := by
  have h : row flat p n i + p i = mass p n := by
    have he : p i = ∑ j ∈ range (n+1), if j = i then p j else 0 := by
      simp [mem_range.mpr (show i < n+1 by omega)]
    unfold row mass
    rw [he,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j; simp [flat,lag]
    · have hne : lag j i ≠ 0 := by unfold lag; omega
      simp [flat,hne,hj]
  exact eq_sub_of_add_eq h

theorem flat_identity (R : ℕ → ℝ) (n : ℕ) :
    form flat (P R (n+1)) (Q R n) (n+1) n =
      ∑ i ∈ range (n+1), Q R n i * (mass (P R (n+1)) (n+1) - P R (n+1) i) := by
  rw [swap]
  exact sum_congr rfl fun i hi => by rw [flat_row _ (by have := mem_range.mp hi; omega)]

end Echo
