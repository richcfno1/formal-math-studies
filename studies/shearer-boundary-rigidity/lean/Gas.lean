import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
open scoped Classical
noncomputable section
namespace Shearer
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

def Free (S : Finset V) : Prop := ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j

def away (S : Finset V) (v : V) : Finset V := S.filter (fun i => ¬ G.Adj v i)

def Z {R : Type*} [CommRing R] (p : V → R) (S : Finset V) : R :=
  ∑ I ∈ S.powerset, if Free G I then ∏ i ∈ I, -p i else 0

def Interior (p : V → ℝ) (S : Finset V) : Prop := ∀ T ⊆ S, 0 < Z G p T

def Closed (p : V → ℝ) (S : Finset V) : Prop := ∀ T ⊆ S, 0 ≤ Z G p T

def ray (p : V → ℝ) (t : ℂ) (i : V) : ℂ := t * p i

end Shearer
