import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A stationary finite chain with two observed blocks and a controllable reversal. -/
noncomputable section
namespace Lump
open Finset

structure Chain (S : Type) [Fintype S] where
  μ : S → ℝ
  bit : S → Bool
  p : S → S → ℝ
  q : S → S → ℝ
  pos : ∀ i, 0 < μ i
  total : ∑ i, μ i = 1
  onto : Function.Surjective bit
  nonneg : ∀ i j, 0 ≤ p i j
  row : ∀ i, ∑ j, p i j = 1
  back : ∀ i, ∑ j, q i j = 1
  balance : ∀ i j, μ i * p i j = μ j * q j i

variable {S : Type} [Fintype S] (M : Chain S)

def blend (s a b : ℝ) := ((1+s)*a + (1-s)*b)/2

def kernel (s : ℝ) (i j : S) := blend s (M.p i j) (M.q i j)

def gate (b : Bool) (i : S) : ℝ := if M.bit i = b then 1 else 0

def Strict : Prop := ∀ i j, 0 < M.p i j

theorem sum_blend {ι : Type} [Fintype ι] (s : ℝ) (a b : ι → ℝ) :
    ∑ i, blend s (a i) (b i) = blend s (∑ i, a i) (∑ i, b i) := by
  simp only [blend, div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← mul_sum]

theorem blend_swap (s a b : ℝ) : blend (-s) b a = blend s a b := by
  unfold blend
  ring

theorem kernel_nonneg {s : ℝ} (hs : |s| ≤ 1) (i j : S) : 0 ≤ kernel M s i j := by
  have hq : 0 ≤ M.q i j := by
    apply nonneg_of_mul_nonneg_right _ (M.pos i)
    rw [← M.balance]
    exact mul_nonneg (M.pos _).le (M.nonneg _ _)
  obtain ⟨lo,hi⟩ := abs_le.mp hs
  exact div_nonneg (add_nonneg (mul_nonneg (by linarith) (M.nonneg _ _))
    (mul_nonneg (by linarith) hq)) (by norm_num)

theorem kernel_row (s : ℝ) (i : S) : ∑ j, kernel M s i j = 1 := by
  unfold kernel
  rw [sum_blend, M.row, M.back]
  unfold blend
  ring

theorem reverse (s : ℝ) (i j : S) :
    M.μ i * kernel M s i j = M.μ j * kernel M (-s) j i := by
  unfold kernel blend
  linear_combination (1+s)/2 * M.balance i j - (1-s)/2 * M.balance j i

theorem stationary (s : ℝ) (j : S) : ∑ i, M.μ i * kernel M s i j = M.μ j := by
  simp_rw [reverse M s]
  rw [← mul_sum, kernel_row, mul_one]

/-- A step lists its orientation and the bit observed on arrival. -/
abbrev Trace := List (ℝ × Bool)

def predict : Trace → S → ℝ
  | [], _ => 1
  | (s,b)::xs, i => ∑ j, kernel M s i j * gate M b j * predict xs j

def word (b : Bool) (xs : Trace) := ∑ i, M.μ i * gate M b i * predict M xs i

def Can (R : ℝ → ℝ → Prop) (s t : ℝ) : Prop := |s| ≤ 1 ∧ |t| ≤ 1 ∧ R s t

def legal (R : ℝ → ℝ → Prop) : Trace → Prop
  | [] => True
  | [(s,_)] => |s| ≤ 1
  | (s,_)::(t,b)::l => Can R s t ∧ legal R ((t,b)::l)

def Indistinguishable {T : Type} [Fintype T] (N : Chain T) (R : ℝ → ℝ → Prop) :=
  ∀ b xs, legal R xs → word M b xs = word N b xs

def hit (s : ℝ) (i : S) : ℝ := ∑ j, kernel M s i j * gate M true j

def Lumpable : Prop := ∀ i j, M.bit i = M.bit j → hit M 1 i = hit M 1 j

theorem forward (i j : S) : kernel M 1 i j = M.p i j := by
  unfold kernel blend
  ring

theorem complement (s : ℝ) (i : S) :
    ∑ j, kernel M s i j * gate M false j = 1 - hit M s i := by
  apply eq_sub_of_add_eq
  rw [hit, ← sum_add_distrib, ← kernel_row M s i]
  apply sum_congr rfl
  intro j _
  cases h : M.bit j <;> simp [gate, h]

end Lump
