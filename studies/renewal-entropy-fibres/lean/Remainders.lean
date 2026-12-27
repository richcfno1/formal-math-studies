import Limits
import Mathlib.Tactic.LinearCombination

/-!
# Finite remainder obstruction

The fourteen algebraic states are closed under all admissible digit
steps. In particular no remainder lies strictly between q + q² and 1 + q.
-/

noncomputable section
namespace Renewal

def Reach (q s : ℝ) : Prop :=
  s = 1 ∨
  s = q + q^2 ∨
  s = -1 + q + q^2 ∨
  s = 1 + q ∨
  s = q ∨
  s = 1 - q^2 ∨
  s = 1 + q + q^2 ∨
  s = 0 ∨
  s = q^2 ∨
  s = 1 + 2*q + q^2 ∨
  s = 2*q + q^2 ∨
  s = 2 + q ∨
  s = 2*q + 2*q^2 ∨
  s = 1 + 2*q

variable {q s t d : ℝ}

theorem digit_cases (a : Mask) (i : ℕ) : bit a i = 0 ∨ bit a i = 1 := by
  unfold bit
  split <;> simp

set_option maxHeartbeats 1000000 in
theorem next_reachable (h : Plastic q) (hs : Reach q s) (hd : d = 0 ∨ d = 1)
    (e : s = q * (d + t)) (hn : 0 ≤ t) (hm : t ≤ 1 + 2*q + q^2) : Reach q t := by
  have hl := mul_nonneg h.1.le hn
  have hu := mul_le_mul_of_nonneg_left hm h.1.le
  obtain ⟨hq,hq'⟩ := plastic_bracket h
  have hq2 := pow_le_pow_left₀ (by norm_num) hq 2
  have hq2' := pow_le_pow_left₀ h.1.le hq' 2
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl
  · suffices t = q + q^2 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · suffices t = -1 + q + q^2 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · suffices t = 1 + q by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · suffices t = q by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · suffices t = 1 - q^2 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · exfalso
    linarith only [e, h.2, hl, hu, hq, hq', hq2, hq2']
  · suffices t = 1 + q + q^2 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · suffices t = q + q^2 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · suffices t = 1 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · suffices t = 0 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · suffices t = q^2 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · exfalso
    linarith only [e, h.2, hl, hu, hq, hq', hq2, hq2']
  · suffices t = 1 + 2*q + q^2 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · suffices t = 2*q + q^2 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · suffices t = 0 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · exfalso
    linarith only [e, h.2, hl, hu, hq, hq', hq2, hq2']
  · suffices t = q by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · exfalso
    linarith only [e, h.2, hl, hu, hq, hq', hq2, hq2']
  · exfalso
    linarith only [e, h.2, hl, hu, hq, hq', hq2, hq2']
  · suffices t = 1 + 2*q + q^2 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · suffices t = 2 + q by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · suffices t = 1 + q by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · exfalso
    linarith only [e, h.2, hl, hu, hq, hq', hq2, hq2']
  · suffices t = 2*q + 2*q^2 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · exfalso
    linarith only [e, h.2, hl, hu, hq, hq', hq2, hq2']
  · suffices t = 1 + 2*q by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]
  · exfalso
    linarith only [e, h.2, hl, hu, hq, hq', hq2, hq2']
  · suffices t = 1 + q + q^2 by simp [Reach, this]
    apply mul_left_cancel₀ h.1.ne'
    linarith only [e, h.2]

theorem reach_rest (h : Plastic q) {a : Mask} (ha : Normal q a) (n : ℕ) :
    Reach q (moment q (rest a n) 0) := by
  induction n with
  | zero => rw [rest_zero]; exact Or.inl ha
  | succ n ih =>
    have he := moment_zero_step h (rest a n)
    rw [rest_add] at he
    apply next_reachable h ih (digit_cases _ _) he (moment_nonneg h _ _)
    rw [← full_mass h]
    exact moment_le_full h _ _

theorem no_middle (h : Plastic q) (hs : Reach q s) :
    s ≤ q + q^2 ∨ 1 + q ≤ s := by
  obtain ⟨hq,hq'⟩ := plastic_bracket h
  have hq2 := pow_le_pow_left₀ (by norm_num) hq 2
  have hq2' := pow_le_pow_left₀ h.1.le hq' 2
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (left; linarith) | (right; linarith)

end Renewal
