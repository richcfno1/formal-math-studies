import Subsequences
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace Permutations

def Probability {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

noncomputable def expected {n : ℕ} (p : Perm n → ℝ) : ℝ :=
  ∑ π, ∑ τ, p π * p τ * lcs π τ

/-- Bukh–Zhou 9 and the first assertion of Houdré–Xu 1. -/
def Conjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∀ p : Perm n → ℝ, Probability p → Real.sqrt n ≤ expected p

variable {A B : Type} [Fintype A] [Fintype B]

/- Push-forward of the uniform distribution. Collisions add mass. -/
open scoped Classical in
noncomputable def law (w : B → A) (a : A) : ℝ :=
  ∑ b, if w b = a then (1 : ℝ) / Fintype.card B else 0

theorem integrate (w : B → A) (f : A → ℝ) :
    ∑ a, law w a * f a = ∑ b, f (w b) / Fintype.card B := by
  classical
  unfold law
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [div_eq_mul_inv, mul_comm]

theorem normalized (w : B → A) [Nonempty B] : Probability (law w) := by
  constructor
  · intro a
    unfold law
    refine Finset.sum_nonneg fun _ _ => ?_
    split <;> positivity
  · have h := integrate w (fun _ => 1)
    have hc : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simpa [hc] using h

theorem integrate_iid {n : ℕ} (w : B → Perm n) :
    expected (law w) =
      ∑ z, (∑ b, (lcs (w z) (w b) : ℝ) / Fintype.card B) / Fintype.card B := by
  unfold expected
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [integrate w (fun a => ∑ τ, law w τ * lcs a τ)]
  exact Finset.sum_congr rfl fun z _ =>
    congrArg (fun x : ℝ => x / Fintype.card B) (integrate w (fun a => lcs (w z) a))

theorem by_rows {n b : ℕ} [Nonempty B] (w : B → Perm n)
    (h : ∀ z, ∑ y, lcs (w z) (w y) ≤ b * Fintype.card B) : expected (law w) ≤ b := by
  have hc : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [integrate_iid]
  calc
    _ ≤ ∑ _z : B, (b : ℝ) / Fintype.card B := by
      apply Finset.sum_le_sum
      intro z _
      apply div_le_div_of_nonneg_right _ hc.le
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul,← div_eq_mul_inv,div_le_iff₀ hc]
      exact_mod_cast h z
    _ = b := by
      simp [← mul_div_assoc, mul_comm _ (b : ℝ), hc.ne']

end Permutations
