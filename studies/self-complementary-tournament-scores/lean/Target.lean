import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.SetTheory.Cardinal.Finite

namespace Score
noncomputable section
open Finset

def Half (m : ℕ) (u : List ℕ) : Prop :=
  u.length = m ∧ u.Pairwise (· ≤ ·) ∧ (∀ a ∈ u, a ≤ m) ∧
  ∀ j : ℕ, j ≤ m → j.choose 2 ≤ (u.take j).sum

def A (m : ℕ) := Nat.card {u : List ℕ // Half m u}
def B (m : ℕ) := Nat.centralBinom m
def conv (a b : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range (n+1), a j * b (n-j)
def prefixMass (a : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, a j * 4^(n-j)

structure Estimates (a : ℕ → ℕ) : Prop where
  init : a 0 = 1
  lo : ∀ n, B n ≤ conv a a n
  hi : ∀ n, conv a a n ≤ B (n+2)
  marklo : ∀ n, prefixMass a n ≤ 4*(n*a n)
  markhi : ∀ n, n*a n ≤ prefixMass a n

def Order (f : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n →
    (2^n)^4 ≤ C * n^3 * f n ^ 4 ∧ n^3 * f n ^ 4 ≤ C * (2^n)^4

end
end Score
