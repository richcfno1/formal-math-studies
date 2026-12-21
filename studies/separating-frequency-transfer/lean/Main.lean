import Mixture
import Gram
import Slices
import Estimates
import Crown

namespace Slope
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {h : ℕ} {q c : ℝ}

theorem ic_transfer (cap : Cap q) (hq : 0 ≤ q) {B : Fam α}
    (ic : IC B) (zero : ∅ ∈ B) (sep : Separated B)
    (hh : 2 ≤ h) (lb : ∀ x, h ≤ degree B x) :
    Fintype.card α + h ≤ B.card ∧
    ((h : ℝ) - 1)^2 * Real.log h ≤
      q * h * ((B.card : ℝ) - Fintype.card α - 1) * Real.log B.card := by
  obtain ⟨R, C, A, cnt, sub, self, sz, ac, ar, az, am⟩ := slices ic zero sep hh lb
  obtain ⟨o⟩ := ‹Nonempty α›
  have r := card_le_card (ar o)
  rw [az] at r
  have eq : (B.card : ℝ) - Fintype.card α - 1 = R.card := by
    rw [← cnt, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    ring
  rw [eq]
  refine ⟨by omega, transfer_arithmetic hq hh (by omega) ?_⟩
  intro a b ha gap
  obtain ⟨f, hf⟩ := gram ac ar az am a ha
  obtain ⟨x, hx⟩ := mixture cap hq ic zero hh (fun t => C (f t))
    (fun t => sub (f t)) (fun t => self (f t)) (fun t => sz (f t)) b ha gap
  have low := hf x
  rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one] at low
  exact low.trans (mul_le_mul_of_nonneg_left (add_le_add_left hx _) (by positivity))

variable {F : Fam α}

/-- Transfer any universal frequency lower bound to a separated family
with at least h omissions per point. -/
theorem frequency_transfer (univBound : Universal c) (hc : c ≤ 1)
    (uc : UC F) (top : univ ∈ F) (sep : Separated F)
    (hh : 2 ≤ h) (avoid : ∀ x, degree F x + h ≤ F.card) :
    Fintype.card α + h ≤ F.card ∧
    ((h : ℝ) - 1)^2 * Real.log h ≤
      (1-c) * h * ((F.card : ℝ) - Fintype.card α - 1) * Real.log F.card := by
  obtain ⟨B, eq, ic, zero, s, lb⟩ := complement_data uc top sep avoid
  rw [← eq]
  exact ic_transfer (cap_of_universal univBound) (sub_nonneg.mpr hc) ic zero s hh lb

theorem frequency_linear (univBound : Universal c) (hc : c ≤ 1)
    (uc : UC F) (top : univ ∈ F) (sep : Separated F)
    (hh : 2 ≤ h) (avoid : ∀ x, degree F x + h ≤ F.card) :
    (h : ℝ) ≤ (1-c) * ((F.card : ℝ) - Fintype.card α - 1) + 2 +
      F.card / Real.log F.card := by
  obtain ⟨le, bound⟩ := frequency_transfer univBound hc uc top sep hh avoid
  have e : (F.card : ℝ) - Fintype.card α - 1 = ↑(F.card - Fintype.card α - 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [e] at bound ⊢
  exact linear_estimate hh (by omega) bound

/-- An explicit finite sufficient condition for a point of frequency at least one half. -/
theorem half_test (univBound : Universal c) (hc : c ≤ 1)
    (uc : UC F) (top : univ ∈ F) (sep : Separated F) (big : 2 ≤ F.card)
    (test : (1-c) * ((F.card : ℝ) - Fintype.card α - 1) * Real.log F.card <
      ((F.card : ℝ) / 2 - 2) * Real.log ((F.card : ℝ) / 2)) :
    ∃ x, F.card ≤ 2 * degree F x := by
  by_contra! bad
  let h := F.card / 2 + 1
  have hh : 2 ≤ h := by unfold h; omega
  have avoid (x) : degree F x + h ≤ F.card := by
    specialize bad x
    unfold h
    omega
  have bound := (frequency_transfer univBound hc uc top sep hh avoid).2
  have hp : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have le : (F.card : ℝ) / 2 ≤ h := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show F.card ≤ h * 2 by unfold h; omega)
  have p : (1 : ℝ) ≤ (F.card : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), one_mul]
    exact_mod_cast big
  have logle := Real.log_le_log (by linarith : 0 < (F.card : ℝ) / 2) le
  have sq : ((F.card : ℝ) / 2 - 2) * h ≤ ((h : ℝ) - 1)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right le hp.le]
  have low := mul_le_mul sq logle (Real.log_nonneg p) (sq_nonneg _)
  linarith only [low, bound, mul_lt_mul_of_pos_right test hp]

end Slope
