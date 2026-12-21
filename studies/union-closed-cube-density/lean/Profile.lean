import Cube

/-! # Lower bounds on the edge profile at dyadic arguments -/

namespace Trigger
open Finset
noncomputable section

theorem third_profile (n x : ℕ) (h : (x : ℝ) ≤ (2:ℝ)^n) :
    (0 ≤ profile n x) ∧
    (3 * (x : ℝ) ≤ (2:ℝ)^n → 2 * (x:ℝ) ≤ profile n x) ∧
    (3 * (x : ℝ) ≤ 2 * (2:ℝ)^n → (x:ℝ) ≤ profile n x) ∧
    ((2:ℝ)^n ≤ 3 * (x:ℝ) → (2:ℝ)^n - x ≤ profile n x) ∧
    (2 * (2:ℝ)^n ≤ 3 * (x:ℝ) → 2 * ((2:ℝ)^n - x) ≤ profile n x) := by
  induction n generalizing x with
  | zero =>
    have hx : x ≤ 1 := by simpa using h
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl|rfl <;> norm_num [profile]
  | succ n ih =>
    rw [pow_succ] at h
    rw [profile, pow_succ]
    have xp : (0:ℝ) ≤ x := by positivity
    by_cases h₁ : (x:ℝ) ≤ (2:ℝ)^n
    · rw [min_eq_left (show (x:ℝ) ≤ (2:ℝ)^n*2 - x by linarith)]
      obtain ⟨v,w,z,u,t⟩ := ih x h₁
      dsimp only
      refine ⟨by linarith, fun a => ?_, fun _ => by linarith, fun _ => ?_, fun _ => by linarith⟩
      · linarith [z (by linarith)]
      · by_cases hx : 3 * (x:ℝ) ≤ 2 * (2:ℝ)^n
        · linarith [z hx]
        · linarith [t (by linarith)]
    · rw [min_eq_right (show (2:ℝ)^n*2 - x ≤ x by linarith)]
      let y : ℕ := 2^n*2-x
      have hx : x ≤ 2^n*2 := by exact_mod_cast h
      have hy : (y:ℝ) = (2:ℝ)^n*2-x := by
        unfold y
        rw [Nat.cast_sub hx]
        push_cast
        rfl
      obtain ⟨v,w,z,u,t⟩ := ih y (by linarith)
      dsimp only
      rw [← hy]
      refine ⟨by linarith, fun _ => by linarith, fun _ => ?_, fun _ => by linarith, fun _ => ?_⟩
      · linarith [t (by linarith)]
      · linarith [z (by linarith)]

theorem root_profile (n x : ℕ) (h : 3 * (x:ℝ) ≤ 2 * (2:ℝ)^n) :
    (x:ℝ) ≤ profile n x := by
  have hp : (0:ℝ) ≤ x := by positivity
  exact (third_profile n x (by linarith)).2.2.1 h

end
end Trigger
