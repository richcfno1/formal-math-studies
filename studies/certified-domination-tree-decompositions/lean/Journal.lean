import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.DeriveFintype

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false

/-- Domination as in Section 1, using open neighbourhoods for vertices outside D. -/
def dominates (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∉ D → ∃ w ∈ D, G.Adj v w

def twoOut (G : SimpleGraph V) (D : Finset V) (v : V) : Prop :=
  ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ a ∉ D ∧ b ∉ D

def certified (G : SimpleGraph V) (D : Finset V) : Prop :=
  dominates G D ∧ ∀ v ∈ D, (∀ w, G.Adj v w → w ∈ D) ∨ twoOut G D v

def pairing (G : SimpleGraph V) (D : Finset V) : Prop :=
  dominates G D ∧ ∀ v ∈ D, twoOut G D v

def dd2 (G : SimpleGraph V) : Prop := ∃ D, pairing G D

def minimalDD (G : SimpleGraph V) : Prop := dd2 G ∧ ∀ H ≤ G, dd2 H → G ≤ H

/-- For a tree the edge-minimal spanning DD2 subgraphs are its structural decompositions. -/
def decomposition (G H : SimpleGraph V) : Prop := H ≤ G ∧ H.IsAcyclic ∧ minimalDD H

theorem dom_possible (G : SimpleGraph V) :
    ∃ n : ℕ, ∃ D : Finset V, dominates G D ∧ #D = n :=
  ⟨_,univ,fun v h => (h (mem_univ v)).elim,rfl⟩

theorem cert_possible (G : SimpleGraph V) :
    ∃ n : ℕ, ∃ D : Finset V, certified G D ∧ #D = n :=
  ⟨_,univ,⟨fun v h => (h (mem_univ v)).elim,fun _ _ => Or.inl (fun _ _ => mem_univ _)⟩,rfl⟩

def gamma (G : SimpleGraph V) : ℕ := Nat.find (dom_possible G)
def gammaCer (G : SimpleGraph V) : ℕ := Nat.find (cert_possible G)

theorem dom_opt (G : SimpleGraph V) : ∃ D, dominates G D ∧ #D = gamma G :=
  Nat.find_spec (dom_possible G)

theorem cert_opt (G : SimpleGraph V) : ∃ D, certified G D ∧ #D = gammaCer G :=
  Nat.find_spec (cert_possible G)

theorem dom_le {D : Finset V} (h : dominates G D) : gamma G ≤ #D :=
  Nat.find_min' (dom_possible G) ⟨D,h,rfl⟩

theorem cert_le {D : Finset V} (h : certified G D) : gammaCer G ≤ #D :=
  Nat.find_min' (cert_possible G) ⟨D,h,rfl⟩

theorem gamma_le (G : SimpleGraph V) : gamma G ≤ gammaCer G := by
  obtain ⟨D,h,hd⟩ := cert_opt G
  exact hd ▸ dom_le h.1

theorem pairing_cert {D : Finset V} (h : pairing G D) : certified G D :=
  ⟨h.1,fun v z => Or.inr (h.2 v z)⟩

/-- All neighbours, with no hidden extra edges. -/
def leaf (G : SimpleGraph V) (v c : V) : Prop :=
  G.Adj v c ∧ ∀ w, G.Adj v w → w = c

def middle (G : SimpleGraph V) (v a b : V) : Prop :=
  a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ ∀ w, G.Adj v w → w = a ∨ w = b

def twig (G : SimpleGraph V) (c v : V) : Prop :=
  ∃ w, middle G v c w ∧ leaf G w v

def star (G : SimpleGraph V) (c : V) : Prop :=
  (∃ a b, a ≠ b ∧ G.Adj c a ∧ G.Adj c b) ∧ ∀ w, G.Adj c w → leaf G w c

/-- The article permits any positive number of leaves in cor(K1). -/
def oneCentre (G : SimpleGraph V) (c : V) : Prop :=
  (∃ v, G.Adj c v) ∧ ∀ v, G.Adj c v → twig G c v

def endBundle (G : SimpleGraph V) (c q : V) : Prop :=
  (∃ v, v ≠ q ∧ G.Adj c v) ∧ ∀ v, v ≠ q → G.Adj c v → twig G c v

/-- Subdivide the central edge and every pendant edge of cor(K2) once. -/
def twoCentres (G : SimpleGraph V) (c : V) : Prop :=
  ∃ q d, middle G q c d ∧ endBundle G c q ∧ endBundle G d q

def good (G : SimpleGraph V) : Prop :=
  ∀ x, ∃ c, G.Reachable x c ∧ (star G c ∨ oneCentre G c ∨ twoCentres G c)

def conjecture (G : SimpleGraph V) : Prop :=
  gamma G = gammaCer G ↔ ∃ H, decomposition G H ∧ good H

def allReadings (G : SimpleGraph V) : Prop :=
  gamma G = gammaCer G ↔ (∃ H, decomposition G H) ∧ ∀ H, decomposition G H → good H

end Certified
