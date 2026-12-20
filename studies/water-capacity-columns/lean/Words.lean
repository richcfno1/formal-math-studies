import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-! Physical water depth of a column in a word. Heights start at one.
There are n positions and m legal heights. -/
namespace Water
open Finset

abbrev Word (n m : ℕ) := Fin n → Fin m
abbrev Weight (n m : ℕ) := Word n m → ℝ
variable {n m d : ℕ} (f : Word n m) (i : Fin n)

def height (i : Fin n) := (f i).val + 1

def left (i : Fin n) := univ.filter fun j => j < i
def right (i : Fin n) := univ.filter fun j => i < j

def depth :=
  min ((left i).sup (height f)) ((right i).sup (height f)) - height f i

def high (d : ℕ) (j : Fin n) := height f i + d ≤ height f j

theorem depth_iff (h : 0 < d) :
    d ≤ depth f i ↔ (∃ j < i, high f i d j) ∧ (∃ j > i, high f i d j) := by
  have e : (⊥ : ℕ) < height f i + d := by simp [height]
  unfold depth
  rw [show d ≤ min ((left i).sup (height f)) ((right i).sup (height f)) - height f i ↔
    height f i + d ≤ min ((left i).sup (height f)) ((right i).sup (height f)) by omega]
  simp [le_min_iff,Finset.le_sup_iff e,left,right,high]

theorem depth_bound : depth f i < m := by
  have h : (left i).sup (height f) ≤ m := by
    apply Finset.sup_le
    intro j _
    exact (f j).isLt
  unfold depth height at *
  omega

def Exchangeable (w : Weight n m) :=
  ∀ (σ : Equiv.Perm (Fin n)) (f : Word n m), w (f ∘ σ) = w f

def atCol (v : Fin n → ℝ) (a : ℕ) : ℝ := if h : a < n then v ⟨a,h⟩ else 0

def total (w : Weight n m) :=
  atCol fun i => ∑ f, w f * depth f i

def tail (w : Weight n m) (d : ℕ) :=
  atCol fun i => ∑ f, if d ≤ depth f i then w f else 0

/-- One-based column number as used in the paper. -/
def g (n j : ℕ) :=
  if h : 1 ≤ j ∧ j ≤ n then ∑ f : Word n n, depth f ⟨j-1,by omega⟩ else 0

def Conjecture :=
  ∀ n j k : ℕ, 0 < n → 2 ≤ j → j < k → 2*k ≤ n+1 → g n j < g n k

end Water
