import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
namespace OddGrids

abbrev Point := ℤ × ℤ

def grid (w h : ℤ) : Finset Point :=
  Ico 0 w ×ˢ Ico 0 h

theorem box {w h : ℤ} {a : Point} : a ∈ grid w h ↔
    (0 ≤ a.1 ∧ a.1 < w) ∧ 0 ≤ a.2 ∧ a.2 < h := by
  simp [grid]

theorem area {w h : ℤ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    ((grid w h).card : ℤ) = w*h := by
  simp [grid, Int.card_Ico, hw, hh]

def Increasing (c : Finset Point) : Prop :=
  ∀ a ∈ c, ∀ b ∈ c, a ≠ b →
    (a.1 < b.1 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ b.2 < a.2)

def Decreasing (c : Finset Point) : Prop :=
  ∀ a ∈ c, ∀ b ∈ c, a ≠ b →
    (a.1 < b.1 ∧ b.2 < a.2) ∨ (b.1 < a.1 ∧ a.2 < b.2)

def RankBound : Prop :=
  ∀ {w h r s : ℤ} (R B : Finset Point),
    0 ≤ r → 0 ≤ s → r+s < w → r+s < h →
    grid w h ⊆ R ∪ B →
    (∀ c ⊆ R, Increasing c → (c.card : ℤ) ≤ r) →
    (∀ c ⊆ B, Decreasing c → (c.card : ℤ) ≤ s) →
    w*h ≤ (w+h)*(r+s)-r^2-r*s-s^2

end OddGrids
