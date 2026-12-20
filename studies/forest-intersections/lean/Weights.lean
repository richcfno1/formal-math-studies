import Bounds
import Scalar
import Basics

/-! # Root contributions and normalization -/
namespace ForestMeet
open Finset
noncomputable section
variable {ι : Type} [DecidableEq ι]

theorem real_pos {A : Model ι} (h : Valid A) : 0 < (A.n : ℝ) := by
  exact_mod_cast n_pos h

theorem real_two {A : Model ι} (h : Valid A) : (2 : ℝ) ≤ A.n + 1 := by
  have hh : 2 ≤ A.n + 1 := Nat.succ_le_succ (n_pos h)
  exact_mod_cast hh

theorem root_w (A : Model ι) (i j : ι) :
    ((A.n : ℝ)+1) * (rooted A i).w j =
    (A.n : ℝ)*A.w j + toll (A.n+1 : ℝ)*chi i j := by
  simp only [rooted, toll, massLog, add_sub_cancel_right]
  rw [mul_div_cancel₀ _ (by positivity)]

theorem root_p (A : Model ι) (i j : ι) :
    ((A.n : ℝ)+1) * (rooted A i).p j =
    (A.n : ℝ)*A.p j + bit (insert i A.top) j := by
  simp only [rooted]
  rw [mul_div_cancel₀ _ (by positivity)]

theorem w_nonneg {A : Model ι} (h : Valid A) (j : ι) : 0 ≤ A.w j := by
  induction h with
  | leaf => exact le_rfl
  | prod _ _ _ a b => exact add_nonneg a b
  | @root A i ha _ a =>
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (A.n : ℝ)+1)
    rw [root_w]
    have hc : 0 ≤ chi i j := by unfold chi; split <;> norm_num
    exact add_nonneg (mul_nonneg (real_pos ha).le a)
      (mul_nonneg (toll_nonneg (real_two ha)) hc)

theorem p_nonneg {A : Model ι} (h : Valid A) (j : ι) : 0 ≤ A.p j := by
  have h0 : 0 ≤ (A.n : ℝ)*A.p j := by
    rw [freq h]
    exact sum_nonneg fun _ _ => by unfold bit; split <;> norm_num
  exact nonneg_of_mul_nonneg_right h0 (real_pos h)

theorem p_top {A : Model ι} (h : Valid A) (j : ι) : A.p j ≤ bit A.top j := by
  apply (mul_le_mul_iff_right₀ (real_pos h)).mp
  rw [freq h]
  calc
    _ ≤ ∑ _x ∈ A.rows, bit A.top j := by
      refine sum_le_sum fun x hx => ?_
      by_cases h₁ : j ∈ x
      · simp [bit, h₁, rows_sub h hx h₁]
      · rw [bit, ite_eq_right h₁]
        unfold bit
        split <;> norm_num
    _ = _ := by simp [card_rows h]

theorem p_le {A : Model ι} (h : Valid A) (j : ι) : A.p j ≤ 1 := by
  apply (p_top h j).trans
  unfold bit
  split <;> norm_num

theorem p_off {A : Model ι} (h : Valid A) {j : ι} (hj : j ∉ A.top) : A.p j = 0 :=
  le_antisymm ((p_top h j).trans (by simp [bit, hj])) (p_nonneg h _)

variable [Fintype ι]

theorem sum_w {A : Model ι} (h : Valid A) : ∑ j, A.w j = Real.log A.n := by
  induction h with
  | leaf => simp [fixed]
  | @prod A B ha hb _ a b =>
    simp only [parallel, Nat.cast_mul, sum_add_distrib, a, b,
      Real.log_mul (real_pos ha).ne' (real_pos hb).ne']
  | @root A i _ _ a =>
    apply mul_left_cancel₀ (by positivity : (A.n : ℝ)+1 ≠ 0)
    rw [mul_sum]
    simp only [root_w, sum_add_distrib, ← mul_sum, a]
    have hh : (∑ j, chi i j) = 1 := by simp [chi]
    rw [hh]
    simp only [rooted, toll, massLog, add_sub_cancel_right, Nat.cast_add, Nat.cast_one]
    ring

end
end ForestMeet
