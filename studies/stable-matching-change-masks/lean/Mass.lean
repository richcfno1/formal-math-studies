import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fractional stability with arbitrary mass. Scores increase from best to worst. -/
namespace Marriage

open Finset

variable {V K : Type} [Fintype V] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def Strict (A : V → V → ℕ) : Prop := ∀ i, Function.Injective (A i)

def Stable (A B : V → V → ℕ) (p : Equiv.Perm V) : Prop :=
  ∀ i j, A i (p i) ≤ A i j ∨ B j (p.symm j) ≤ B j i

def pre (a : V → ℕ) (x : V → K) (j : V) : K :=
  ∑ k, if a k < a j then x k else 0

def col (x : V → V → K) (j i : V) := x i j

def slack (A B : V → V → ℕ) (x : V → V → K) (u : K) (i j : V) :=
  pre (A i) (x i) j + x i j + pre (B j) (col x j) i - u

def Fair (A B : V → V → ℕ) (x : V → V → K) (u : K) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j, x i j = u) ∧ (∀ j, ∑ i, x i j = u) ∧
  ∀ i j, 0 ≤ slack A B x u i j

variable {a : V → ℕ} {x : V → K} {u : K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem moment (ha : Function.Injective a) (hx : ∑ j, x j = u) :
    ∑ j, (x j * pre a x j + x j * x j + x j * pre a x j) = u * u := by
  classical
  have h : ∑ j, x j * pre a x j =
      ∑ j, ∑ k, if a j < a k then x j * x k else 0 := by
    rw [sum_comm (f := fun j k => if a j < a k then x j * x k else 0)]
    simp only [pre, mul_sum, mul_ite, mul_zero, mul_comm]
  rw [sum_add_distrib, sum_add_distrib, ← hx, sum_mul]
  conv_lhs => rhs; rw [h]
  have diag : ∑ j, x j * x j = ∑ j, ∑ k, if k = j then x j * x k else 0 := by simp
  rw [diag, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pre, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy (a j) (a k) with h₁|h₁|h₁
  · simp [h₁, h₁.not_gt, show k ≠ j from fun h₂ => h₁.ne (congrArg a h₂.symm)]
  · simp [ha h₁]
  · simp [h₁, h₁.not_gt, show k ≠ j from fun h₂ => h₁.ne (congrArg a h₂)]

variable {A B : V → V → ℕ} {X : V → V → K}

theorem tight (ha : Strict A) (hb : Strict B) (h : Fair A B X u)
    {i j : V} (hp : 0 < X i j) :
    pre (A i) (X i) j + X i j + pre (B j) (col X j) i = u := by
  have zero : ∑ i, ∑ j, 2 * (X i j * slack A B X u i j) = 0 := by
    have hh : ∀ i j, 2 * (X i j * slack A B X u i j) =
        (X i j * pre (A i) (X i) j + X i j * X i j + X i j * pre (A i) (X i) j) +
        (X i j * pre (B j) (col X j) i + X i j * X i j + X i j * pre (B j) (col X j) i)
        - 2 * (X i j * u) := by
      intro a b
      unfold slack
      ring
    simp_rw [hh, sum_sub_distrib]
    conv_lhs => lhs; arg 2; ext a; rw [sum_add_distrib]
    rw [sum_add_distrib]
    conv_lhs => lhs; rhs; rw [sum_comm]
    have row := fun i => moment (ha i) (h.2.1 i)
    have column := fun j => moment (hb j) (show ∑ i, col X j i = u from h.2.2.1 j)
    have column' : ∀ j, ∑ i, (X i j * pre (B j) (col X j) i + X i j * X i j +
        X i j * pre (B j) (col X j) i) = u * u := column
    simp_rw [row, column', ← mul_sum, ← sum_mul, h.2.1]
    simp only [sum_const]
    ring
  have nonneg : ∀ a b, 0 ≤ 2 * (X a b * slack A B X u a b) := by
    intro a b
    exact mul_nonneg (by norm_num) (mul_nonneg (h.1 a b) (h.2.2.2 a b))
  have hz := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg (fun b _ => nonneg a b))).mp
    zero i (mem_univ _)
  have hh := (sum_eq_zero_iff_of_nonneg (fun b _ => nonneg i b)).mp hz j (mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (by norm_num))).resolve_left hp.ne')

end Marriage
