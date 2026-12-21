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

theorem third_band (n x : ℕ) (h : 3 * (x:ℝ) ≤ (2:ℝ)^n)
    (l : (2:ℝ)^n ≤ 6 * (x:ℝ)) : (2:ℝ)^n / 2 ≤ profile n x := by
  cases n with
  | zero =>
    have : x = 0 := by
      have hx : 3 * x ≤ 1 := by exact_mod_cast (show 3 * (x:ℝ) ≤ 1 by simpa using h)
      omega
    subst x
    norm_num at l
  | succ n =>
    rw [pow_succ] at h l
    rw [profile, pow_succ, min_eq_left (by linarith)]
    have b := (third_profile n x (by linarith)).2.2.2.1 (by linarith)
    dsimp only
    linarith

theorem scaled_profile (n x j : ℕ) (h : 3 * (2:ℝ)^j * x ≤ (2:ℝ)^n) :
    ((j:ℝ) + 2) * x ≤ profile n x ∧
      ((2:ℝ)^n ≤ 6 * (2:ℝ)^j * x →
        (j:ℝ) * x + (2:ℝ)^n / (2:ℝ)^(j+1) ≤ profile n x) := by
  induction j generalizing n with
  | zero =>
    norm_num at h ⊢
    have xp : (0:ℝ) ≤ x := by positivity
    exact ⟨(third_profile n x (by linarith)).2.1 h, third_band n x h⟩
  | succ j ih =>
    cases n with
    | zero =>
      have a : 1 ≤ (2:ℝ)^(j+1) := one_le_pow₀ (by norm_num)
      have : x = 0 := by
        by_contra hne
        have b : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
        norm_num at h
        nlinarith
      subst x
      norm_num [profile]
    | succ n =>
      rw [pow_succ, pow_succ (2:ℝ) n] at h
      have b : 3 * (2:ℝ)^j * x ≤ (2:ℝ)^n := by linarith
      obtain ⟨i,k⟩ := ih n b
      have x₀ : (0:ℝ) ≤ x := by positivity
      have x₁ : (x:ℝ) ≤ (2:ℝ)^n := by
        nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)]
      rw [profile, pow_succ (2:ℝ) n, min_eq_left (by linarith)]
      dsimp only
      push_cast
      refine ⟨by linarith, fun a => ?_⟩
      rw [pow_succ] at a
      specialize k (by linarith)
      rw [pow_succ (2:ℝ) (j+1), mul_div_mul_right _ _ (by norm_num : (2:ℝ) ≠ 0)]
      linarith

end
end Trigger
