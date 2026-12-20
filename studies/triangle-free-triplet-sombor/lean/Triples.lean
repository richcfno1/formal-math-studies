import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

def NoTriangle (G : SimpleGraph V) := ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x

def CompleteParts (G : SimpleGraph V) (A : Finset V) :=
  ∀ x y, G.Adj x y ↔ (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)

def Balanced (G : SimpleGraph V) :=
  ∃ A : Finset V, A.card = Fintype.card V / 2 ∧ CompleteParts G A

def triples (G : SimpleGraph V) :=
  (univ.powersetCard 3).filter (fun S : Finset V => (G.induce (S : Set V)).Connected)

def mass (G : SimpleGraph V) (S : Finset V) :=
  Real.sqrt (∑ x ∈ S, (G.degree x : ℝ)^2)

def TSO (G : SimpleGraph V) := ∑ S ∈ triples G, mass G S

def Conjecture :=
  ∀ n : ℕ, 4 ≤ n → ∃ B : SimpleGraph (Fin n),
    B.Connected ∧ NoTriangle B ∧ Balanced B ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → NoTriangle G → TSO G ≤ TSO B

def pairs (G : SimpleGraph V) (x : V) := (G.neighborFinset x).powersetCard 2

def centers (G : SimpleGraph V) := univ.sigma (pairs G)

def forget (p : Σ _x : V, Finset V) := insert p.1 p.2

theorem onThree {G : SimpleGraph V} {S : Finset V} :
    S ∈ triples G ↔ S.card = 3 ∧ (G.induce (S : Set V)).Connected := by
  simp [triples]

theorem onCenter {G : SimpleGraph V} {x : V} {U : Finset V} :
    ⟨x,U⟩ ∈ centers G ↔ U ⊆ G.neighborFinset x ∧ U.card = 2 := by
  simp [centers,pairs]

end
end Triple
