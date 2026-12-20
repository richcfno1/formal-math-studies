module

public import Repetition.FiniteWords
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
Finite-word definitions of the three thresholds.
In particular the thresholds are Mathlib real infima, with β > 1 explicit.
The numerator is the length of a nonempty finite factor and the denominator
is its least positive period, by Repetition.LinearFree.
-/
@[expose] public section

namespace Repetition

def Strict (β : ℝ) : Test := fun r p => (r : ℝ) / (p : ℝ) < β
def PlusFree (β : ℝ) : Test := fun r p => (r : ℝ) / (p : ℝ) ≤ β

def linearBounds (k : ℕ) : Set ℝ := {β : ℝ | 1 < β ∧ Linear k (Strict β)}
def weakBounds (k : ℕ) : Set ℝ := {β : ℝ | 1 < β ∧ Weak k (Strict β)}
def intermediateBounds (k : ℕ) : Set ℝ :=
  {β : ℝ | 1 < β ∧ Repetition.Intermediate k (Strict β)}

noncomputable def RT (k : ℕ) : ℝ := sInf (linearBounds k)
noncomputable def CRTW (k : ℕ) : ℝ := sInf (weakBounds k)
noncomputable def CRTI (k : ℕ) : ℝ := sInf (intermediateBounds k)

/-- The expected value for ordinary and weak repetition thresholds. -/
noncomputable def ordinaryValue (k : ℕ) : ℝ :=
  if k = 2 then 2 else if k = 3 then 7 / 4 else if k = 4 then 7 / 5
  else (k : ℝ) / ((k : ℝ) - 1)

noncomputable def intermediateValue (k : ℕ) : ℝ :=
  if k = 2 then 7 / 3 else ordinaryValue k

theorem strict_mono (β : ℝ) : AcceptsLargerPeriod (Strict β) := by
  intro r p q hp hq ok
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (Nat.cast_nonneg r)
    (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hq)) ok

theorem plus_mono (β : ℝ) : AcceptsLargerPeriod (PlusFree β) := by
  intro r p q hp hq ok
  exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg r)
    (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hq)) ok

/-- A factor of length one already forces β > 1. This proof uses only finite lists. -/
theorem one_letter {β : ℝ} {k : ℕ} {w : Word k} (ne : 0 < w.length)
    (free : LinearFree (Strict β) w) : 1 < β := by
  cases w with
  | nil => simp at ne
  | cons a t =>
    have one : LeastPeriod [a] 1 := by
      refine ⟨⟨by decide,by simp⟩,fun p hp => hp.1⟩
    have h := free [a] ⟨[],t,by simp⟩ (by simp) 1 one
    simpa [Strict] using h

theorem linear_gt {k : ℕ} {β : ℝ} (h : Linear k (Strict β)) : 1 < β := by
  obtain ⟨m,pos,w,len,ok⟩ := h 0
  exact one_letter (len ▸ pos) ok

theorem weak_gt {k : ℕ} {β : ℝ} (h : Weak k (Strict β)) : 1 < β := by
  obtain ⟨m,pos,w,len,ok⟩ := h 0
  exact one_letter (w:=w) (by omega) (ok w ⟨[],w,by simp⟩)

theorem intermediate_gt {k : ℕ} {β : ℝ} (h : Repetition.Intermediate k (Strict β)) :
    1 < β := by
  obtain ⟨N,ok⟩ := h
  obtain ⟨w,len,free⟩ := ok (N+1) (by omega)
  exact one_letter (w:=w) (by omega) (free w ⟨[],w,by simp⟩)

end Repetition
