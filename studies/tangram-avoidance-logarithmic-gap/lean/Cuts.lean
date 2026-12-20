import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Tangrams
open List

variable {α : Type} {k : ℕ} {w : List α}

def EvenCounts [DecidableEq α] (u : List α) := ∀ a, u.count a % 2 = 0

/-- The two concatenations agree. Their lists of pieces may be quite different. -/
def HasCuts (k : ℕ) (u : List α) :=
  ∃ p l r : List (List α), p.flatten = u ∧ [] ∉ p ∧ p.length ≤ k + 1 ∧
    p.Perm (l ++ r) ∧ l ≠ [] ∧ r ≠ [] ∧ l.flatten = r.flatten

def Free (k : ℕ) (w : List α) :=
  ∀ x u y, w = x ++ u ++ y → ¬HasCuts k u

def Admits (q k : ℕ) :=
  ∀ N : ℕ, ∃ w : List (Fin q), N ≤ w.length ∧ Free k w

/-- Graph of the minimum. No default value for a missing minimum. -/
def Threshold (k q : ℕ) := Admits q k ∧ ∀ p, Admits p k → q ≤ p

noncomputable def logTwo (k : ℕ) := Real.log (k : ℝ) / Real.log 2

def Problem1 :=
  ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ q : ℕ, Threshold k q ∧ (q : ℝ) ≤ logTwo k + C

/-- Relaxation allowing a finite exceptional set and any admissible size. -/
def EventualUpper :=
  ∃ C : ℝ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ q : ℕ, Admits q k ∧ (q : ℝ) ≤ logTwo k + C

theorem HasCuts.even [DecidableEq α] (h : HasCuts k w) : EvenCounts w := by
  obtain ⟨p,l,r,rfl,_,_,hp,_,_,hr⟩ := h
  intro a
  rw [hp.flatten.count_eq, flatten_append, count_append, hr]
  omega

theorem HasCuts.mono {j : ℕ} (h : HasCuts k w) (d : k ≤ j) : HasCuts j w := by
  obtain ⟨p,l,r,e,hp,b,s,hl,hr,f⟩ := h
  exact ⟨p,l,r,e,hp,by omega,s,hl,hr,f⟩

theorem HasCuts.nonempty (h : HasCuts k w) : w ≠ [] := by
  obtain ⟨p,l,r,rfl,hp,_,e,hl,_,_⟩ := h
  intro he
  have g := e.flatten.symm.trans (he ▸ Perm.refl _ : p.flatten.Perm [])
  cases l with
  | nil => exact hl rfl
  | cons a as =>
    have ha : a ∈ p := e.mem_iff.mpr (by simp)
    have he' := g.eq_nil
    simp at he'
    exact hp (he'.1 ▸ ha)

end Tangrams
