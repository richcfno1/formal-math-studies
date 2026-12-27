import Kernel

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}
open Filter Topology
variable {f g l : ℝ → ℕ → ℝ}

def spent (n : ℕ) (w : ℕ → ℝ) := ∑ k ∈ range n, w (k+1)^2

def penalty (n : ℕ) (p x : ℕ → ℝ) := (aggregate n p x)^2

def factor (R p : ℕ → ℝ) (n : ℕ) := ∑ k ∈ range n, (loadings R p n k)^2

theorem spent_power (n : ℕ) : PowerLaw 2 (spent n) := by
  intro t _ x
  simp only [spent,mul_sum,mul_pow]

theorem penalty_output (hp : ∀ j < n, 0 ≤ p j) : Output n 2 (penalty n p) := by
  refine ⟨?_,?_,?_⟩
  · intro t _ x
    unfold penalty aggregate
    rw [← mul_pow,mul_sum]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)
  · intro x y h
    apply pow_le_pow_left₀
    · exact sum_nonneg fun i hi => mul_nonneg (hp i (mem_range.mp hi)) (h i (mem_range.mp hi)).1
    · exact sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)).2 (hp i (mem_range.mp hi))
  · intro u x hu
    exact (tendsto_finsetSum (f := fun i t => p i * u t i) (a := fun i => p i * x i) (range n)
      (fun i hi => (hu i (mem_range.mp hi)).const_mul (p i))).pow 2

theorem energy_iff (hr : Caps R n) (hp : ∀ j < n, 0 ≤ p j) {C : ℝ} (hc : 0 ≤ C) :
    Controls n R (penalty n p) (spent n) C ↔ factor R p n ≤ C := by
  rw [transfer hr (penalty_output hp) (spent_power n)]
  constructor
  · intro h
    have hw : Weights (up (loadings R p n)) := by
      refine ⟨rfl,fun i => ?_⟩
      cases i with
      | zero => exact le_rfl
      | succ i => exact positive_loadings hr hp i
    have hi := h _ hw
    rw [penalty,adjoint _ _ _ hw.1] at hi
    simp only [up,spent,← pow_two] at hi
    change (factor R p n)^2 ≤ C * factor R p n at hi
    by_contra! hh
    nlinarith
  · intro h u hu
    rw [penalty,adjoint _ _ _ hu.1]
    exact (sum_mul_sq_le_sq_mul_sq (range n) (loadings R p n) (fun k => u (k+1))).trans
      (mul_le_mul_of_nonneg_right h (sum_nonneg (fun _ _ => sq_nonneg _)))

theorem exact_energy (hr : Caps R n) (hp : ∀ j < n, 0 ≤ p j) :
    IsLeast {C : ℝ | 0 ≤ C ∧ Controls n R (penalty n p) (spent n) C} (factor R p n) := by
  have h0 : 0 ≤ factor R p n := sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨⟨h0,(energy_iff hr hp h0).mpr le_rfl⟩,fun _ h => (energy_iff hr hp h.1).mp h.2⟩

end Echo
