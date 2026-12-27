import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The assigned room of agent i is labelled i. Prices and reports are integral. -/

namespace Rent
open Finset

variable {V : Type}

def Supports (W : V → V → ℤ) (x : V → ℤ) : Prop :=
  ∀ i j, x i - x j ≤ W i j

def Inside (l u x : V → ℤ) : Prop := l ≤ x ∧ x ≤ u

def Fair (v : V → V → ℤ) (x : V → ℤ) : Prop :=
  ∀ i j, v i j - x j ≤ v i i - x i

variable [Fintype V]

def total (x : V → ℤ) := ∑ i, x i

def Nearby (v v' : V → V → ℤ) (r : ℤ) : Prop :=
  ∀ i, (∑ j, |v' i j - v i j|) ≤ r

def Robust (v : V → V → ℤ) (r : ℤ) (x : V → ℤ) : Prop :=
  ∀ v', Nearby v v' r → Fair v' x

variable [DecidableEq V]

def margin (v : V → V → ℤ) (r : ℤ) (i j : V) : ℤ :=
  if i = j then 0 else v i i - v i j - r

theorem robust_iff {r : ℤ} (hr : 0 ≤ r) (v : V → V → ℤ) (x : V → ℤ) :
    Robust v r x ↔ Supports (margin v r) x := by
  constructor
  · intro h i j
    by_cases he : i = j
    · simp [he, margin]
    let u := fun a b => v a b + if b = j then r else 0
    have hn : Nearby v u r := by
      intro a
      simp only [u, add_sub_cancel_left]
      rw [sum_eq_single_of_mem j (mem_univ j)]
      · simp [abs_of_nonneg hr]
      · intro b _ hb
        simp [hb]
    have hh := h u hn i j
    simp only [u, ite_true, ite_eq_right he, add_zero] at hh
    rw [margin, ite_eq_right he]
    omega
  · intro h u hu i j
    by_cases he : i = j
    · simp [he]
    have hc := h i j
    rw [margin, ite_eq_right he] at hc
    have hh : ∑ k ∈ ({i,j} : Finset V), |u i k - v i k| ≤ r :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans (hu i)
    rw [sum_pair he] at hh
    have hj := le_abs_self (u i j - v i j)
    have hi := neg_le_abs (u i i - v i i)
    omega

omit [Fintype V] in
theorem fair_iff (v : V → V → ℤ) (x : V → ℤ) :
    Fair v x ↔ Supports (margin v 0) x := by
  unfold Fair Supports
  refine forall_congr' fun i => forall_congr' fun j => ?_
  by_cases hij : i = j
  · simp [hij, margin]
  · simp only [margin, ite_eq_right hij]
    omega

omit [DecidableEq V] in
theorem total_mono {x y : V → ℤ} (h : x ≤ y) : total x ≤ total y :=
  sum_le_sum fun i _ => h i

omit [DecidableEq V] in
theorem total_strict {x y : V → ℤ} (h : x ≤ y) (hne : x ≠ y) : total x < total y := by
  refine lt_of_le_of_ne (total_mono h) fun he => hne ?_
  exact funext fun i => (sum_eq_sum_iff_of_le (fun j _ => h j)).mp he i (mem_univ i)

end Rent
