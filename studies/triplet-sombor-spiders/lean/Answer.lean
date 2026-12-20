import Cycles

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- Ding, Zuo and Jahanbani, MATCH 98 (2027), p. 476, Conjecture 3.
Tree equality is taken up to graph isomorphism. -/
def Conjecture : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IsTree → 6 ≤ Fintype.card V →
    (¬Nonempty (G ≃g pathGraph (Fintype.card V)) →
      TSO (F (Fintype.card V) 3) ≤ TSO G ∧
      (TSO G = TSO (F (Fintype.card V) 3) ↔ Nonempty (G ≃g F (Fintype.card V) 3))) ∧
    (3 ≤ G.maxDegree → G.maxDegree ≤ Fintype.card V - 3 →
      TSO (F (Fintype.card V) G.maxDegree) ≤ TSO G)

theorem answer : Conjecture := by
  intro V _ G h m
  exact ⟨nonpath h m,fun d p => (fixedTree h d (by omega)).1⟩

/-- The first two distinct values among connected graphs, including both ties. -/
theorem ranking {V : Type} [Fintype V] {G : SimpleGraph V}
    (h : G.Connected) (s : 6 ≤ Fintype.card V) :
    let n := Fintype.card V
    TSO (pathGraph n) < TSO (F n 3) ∧
    (TSO G = TSO (pathGraph n) ↔ Nonempty (G ≃g pathGraph n)) ∧
    (TSO G = TSO (F n 3) ↔ Nonempty (G ≃g F n 3)) ∧
    (TSO G = TSO (pathGraph n) ∨ TSO (F n 3) ≤ TSO G) := by
  dsimp
  have g := gap s
  refine ⟨g,?_⟩
  by_cases z : Nonempty (G ≃g pathGraph (Fintype.card V))
  · obtain ⟨i⟩ := z
    have e := (pathValue s i).trans (pathValue s Iso.refl).symm
    have k : TSO G < TSO (F (Fintype.card V) 3) := e.trans_lt g
    refine ⟨iff_of_true e ⟨i⟩,⟨fun r => (k.ne r).elim,?_⟩,Or.inl e⟩
    rintro ⟨j⟩
    exact (isoValue (j.isTree_iff.mpr (Model.modelTree (by decide) (by omega)))
      (by decide) (by omega) j).trans (value (by decide) (by omega)).symm
  obtain ⟨u,v⟩ := connectedSecond h s z
  exact ⟨iff_of_false (g.trans_le u).ne.symm z,v,Or.inr u⟩

end
end Spider
