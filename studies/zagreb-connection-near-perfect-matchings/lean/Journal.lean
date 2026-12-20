import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Zagreb
variable {V : Type} [Fintype V] (G : SimpleGraph V)
variable [DecidableEq V] [DecidableRel G.Adj]

/-- Distance two in a simple graph: different, nonadjacent and having a common neighbour. -/
def conn (x : V) : ℕ :=
  #{z | x ≠ z ∧ ¬ G.Adj x z ∧ ∃ y, G.Adj x y ∧ G.Adj y z}

/-- Sum over undirected edges, counted twice and then halved. -/
def ZC2 : ℕ := (∑ x, ∑ y ∈ G.neighborFinset x, conn G x * conn G y) / 2

/-- A list of m edges with all 2m endpoints different. -/
def hasMatching (m : ℕ) : Prop :=
  ∃ f g : Fin m → V, Function.Injective f ∧ Function.Injective g ∧
    (∀ i j, f i ≠ g j) ∧ ∀ i, G.Adj (f i) (g i)

def matchingNumber (m : ℕ) : Prop :=
  hasMatching G m ∧ ∀ k, hasMatching G k → k ≤ m

/-- The two types of spokes in Figure 10 (r = 1 or r = 2).
All remaining vertices are leaves, attached to the two-valent neighbours. -/
def figure (m r : ℕ) : Prop :=
  ∃ c : V, G.degree c = m + r ∧
    (∀ x, x ≠ c → G.degree x ≤ 2) ∧
    (∀ x, x ≠ c → ¬ G.Adj c x → G.degree x = 1) ∧
    #{x ∈ G.neighborFinset c | G.degree x = 2} = m - 1 ∧
    #{x ∈ G.neighborFinset c | G.degree x = 1} = r + 1

def excess (x : V) : ℕ := G.degree x - 1

def core (A : Finset V) : Finset V := {x ∈ A | 0 < excess G x}

def bound (m r : ℕ) : ℕ := (m - 1) * (m + r - 1) * (m + r + 1)

def cut (A B : Finset V) : Prop := G.IsBipartiteWith A B ∧ A ∪ B = univ

end Zagreb
