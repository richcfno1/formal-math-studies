import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Vertex masses and finite weighted sums. -/

namespace OddCut

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {w : V → ℝ} {d : ℝ}

def Prob (w : V → ℝ) : Prop := (∀ x, 0 < w x) ∧ ∑ x, w x = 1

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_true {p : Prop} (h : p) : bit p = 1 := by simp [bit, h]
theorem bit_false {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit, h]
theorem bit_dec (p : Prop) [Decidable p] : bit p = if p then 1 else 0 := by
  by_cases h : p <;> simp [bit, h]
theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> simp
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> simp

def avg (w f : V → ℝ) : ℝ := ∑ x, w x * f x

def mass (w : V → ℝ) (A : V → Prop) : ℝ := avg w (fun x => bit (A x))

theorem avg_const (hw : Prob w) (a : ℝ) : avg w (fun _ => a) = a := by
  rw [avg, ← sum_mul, hw.2, one_mul]

theorem avg_add (w f g : V → ℝ) : avg w (fun x => f x + g x) = avg w f + avg w g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (w f g : V → ℝ) : avg w (fun x => f x - g x) = avg w f - avg w g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (w f : V → ℝ) (a : ℝ) : avg w (fun x => f x * a) = avg w f * a := by
  simp only [avg, sum_mul, mul_assoc]

theorem avg_sum {I : Type} [Fintype I] (w : V → ℝ) (f : V → I → ℝ) :
    avg w (fun x => ∑ i, f x i) = ∑ i, avg w (fun x => f x i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_comm (w : V → ℝ) (f : V → V → ℝ) :
    avg w (fun x => avg w (f x)) = avg w (fun y => avg w (fun x => f x y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem avg_mono (hw : Prob w) {f g : V → ℝ} (h : ∀ x, f x ≤ g x) :
    avg w f ≤ avg w g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw.1 x).le

theorem avg_le (hw : Prob w) {f : V → ℝ} (h : ∀ x, f x ≤ d) :
    avg w f ≤ d := (avg_mono hw h).trans_eq (avg_const hw _)

theorem avg_nonneg (hw : Prob w) {f : V → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ avg w f := (avg_const hw 0).symm.trans_le (avg_mono hw h)

theorem avg_eq (hw : Prob w) {f g : V → ℝ} (h : ∀ x, f x ≤ g x)
    (he : avg w f = avg w g) (x : V) : f x = g x :=
  mul_left_cancel₀ (hw.1 x).ne' ((sum_eq_sum_iff_of_le (fun y _ =>
    mul_le_mul_of_nonneg_left (h y) (hw.1 y).le)).mp he x (mem_univ x))

theorem mass_mono (hw : Prob w) {A B : V → Prop} (h : ∀ x, A x → B x) :
    mass w A ≤ mass w B := by
  apply avg_mono hw
  intro x
  by_cases ha : A x
  · rw [bit_true ha, bit_true (h x ha)]
  · rw [bit_false ha]
    exact bit_nonneg _

theorem mass_nonneg (hw : Prob w) (A : V → Prop) : 0 ≤ mass w A :=
  avg_nonneg hw fun _ => bit_nonneg _

end
end OddCut
