import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}

def up (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => p i

def seed (i : ℕ) : ℝ := if i = 0 then 1 else 0

def pair (a : ℕ → ℝ) : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (seed,seed)
  | n+1 =>
    let (u,v) := pair a n
    (fun i => up u i + a n * v i, fun i => v i + a n * up u i)

def P (a : ℕ → ℝ) (n : ℕ) := (pair a n).1
def Q (a : ℕ → ℝ) (n : ℕ) := (pair a n).2

def D (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => D a n * (1 - a n ^ 2)

theorem stepP (a : ℕ → ℝ) (n i : ℕ) :
    P a (n+1) i = up (P a n) i + a n * Q a n i := by
  simp [P,Q,pair]

theorem stepQ (a : ℕ → ℝ) (n i : ℕ) :
    Q a (n+1) i = Q a n i + a n * up (P a n) i := by
  simp [P,Q,pair]

theorem support (a : ℕ → ℝ) (hi : n < i) : P a n i = 0 ∧ Q a n i = 0 := by
  induction n generalizing i with
  | zero => simp [P,Q,pair,seed,hi.ne']
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [stepP,stepQ,up,(ih (by omega : n < i)).1,(ih (by omega : n < i+1)).2]
      simp

theorem leading (a : ℕ → ℝ) (n : ℕ) : P a n n = 1 := by
  induction n with
  | zero => simp [P,pair,seed]
  | succ n ih => rw [stepP,up,ih,(support a (Nat.lt_succ_self n)).2,mul_zero,add_zero]

theorem initial (a : ℕ → ℝ) (n : ℕ) : Q a n 0 = 1 := by
  induction n with
  | zero => simp [Q,pair,seed]
  | succ n ih => rw [stepQ,up,ih,mul_zero,add_zero]

theorem constantTerm (a : ℕ → ℝ) (n : ℕ) : P a (n+1) 0 = a n := by
  rw [stepP,up,initial,mul_one,zero_add]

def lag (i j : ℕ) := i-j+(j-i)
theorem symmetric (i j : ℕ) : lag i j = lag j i := by unfold lag; omega
theorem lag_bound (hi : i ≤ n) (hj : j ≤ n) : lag i j ≤ n := by unfold lag; omega

def row (m p : ℕ → ℝ) (n k : ℕ) := ∑ i ∈ range (n+1), p i * m (lag i k)

def Fit (m a : ℕ → ℝ) (N : ℕ) :=
  m 0 = 1 ∧ ∀ j < N, row m (up (P a j)) (j+1) 0 + a j * D a j = 0

def Box (R a : ℕ → ℝ) (N : ℕ) := ∀ j < N, |a j| ≤ R j

def Caps (R : ℕ → ℝ) (N : ℕ) := ∀ j < N, 0 < R j ∧ R j < 1

theorem dpos (h : ∀ j < n, |a j| < 1) : 0 < D a n := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rw [D]
    apply mul_pos (ih (fun j hj => h j (by omega)))
    have := abs_lt.mp (h n (by omega))
    nlinarith

end Echo
