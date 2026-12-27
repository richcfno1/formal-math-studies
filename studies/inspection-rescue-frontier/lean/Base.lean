import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

abbrev Law (X : Type) := (X → ℝ) →ₗ[ℝ] ℝ

structure Prob {X : Type} (q : Law X) : Prop where
  mass : q (fun _ => 1) = 1
  pos : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ q f

variable {X Y : Type}

def atom (x : X) : Law X where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Prob.mono {q : Law X} (h : Prob q) {f g : X → ℝ} (hle : ∀ x, f x ≤ g x) :
    q f ≤ q g := by
  have := h.pos (g - f) (fun x => sub_nonneg.mpr (hle x))
  rwa [map_sub, sub_nonneg] at this

theorem expect_sum (q : Law X) (s : Finset Y) (f : Y → X → ℝ) :
    q (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, q (f j) := by
  rw [← map_sum]
  congr 1
  funext x
  exact (Finset.sum_apply x s f).symm

theorem expect_mul (q : Law X) (c : ℝ) (f : X → ℝ) :
    q (fun x => c * f x) = c * q f := map_smul q c f

theorem Prob.const {q : Law X} (h : Prob q) (c : ℝ) : q (fun _ => c) = c := by
  simpa [h.mass] using expect_mul q c (fun _ => 1)

abbrev Search (V : Type) := Law (Equiv.Perm V)

def hit (j : V) (T : Finset V) : ℝ := if j ∈ T then 1 else 0

-- A flag on the safe target is always ignored.
def Attack (i : V) (p : ℝ) (q : Law (Finset V)) : Prop :=
  Prob q ∧ ∀ j, j ≠ i → q (hit j) = p

def off (i j : V) : ℝ := if i = j then 0 else 1
def tri (i j k : V) : ℝ := off i j * off i k * off j k
def Valid (i j k : V) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

def earlier (i j : V) (r : Equiv.Perm V) : ℝ := if r j < r i then 1 else 0
def last (i j k : V) (r : Equiv.Perm V) : ℝ := off j k * earlier i j r * earlier i k r
def rank (s : Search V) (i : V) : ℝ := ∑ j, s (earlier i j)
def row (s : Search V) (i : V) : ℝ := ∑ j, ∑ k, s (last i j k)

def count (i : V) (T : Finset V) (r : Equiv.Perm V) : ℝ := ∑ j ∈ T, earlier i j r
def win (i : V) (T : Finset V) (r : Equiv.Perm V) : ℝ :=
  if count i T r = 0 then 1 else 0
def rebate (i : V) (T : Finset V) (r : Equiv.Perm V) : ℝ :=
  win i T r - 1 + count i T r
def payoff (s : Search V) (i : V) (q : Law (Finset V)) : ℝ :=
  q (fun T => s (win i T))

def m (V : Type) [Fintype V] : ℝ := (Fintype.card V : ℝ) - 1
def u (V : Type) [Fintype V] (p : ℝ) : ℝ := m V * p - 1
def value (V : Type) [Fintype V] (p : ℝ) : ℝ := 1/2 - u V p / 6

def Guarantees (s : Search V) (p v : ℝ) : Prop :=
  Prob s ∧ ∀ i q, Attack i p q → v ≤ payoff s i q

def Balanced (s : Search V) : Prop :=
  (∀ i, rank s i = m V / 2) ∧ ∀ i j k, Valid i j k → s (last i j k) = 1/3

structure Interior (V : Type) [Fintype V] (p : ℝ) : Prop where
  size : 4 ≤ Fintype.card V
  lo : 0 < u V p
  hi : u V p < 1

end Rescue
