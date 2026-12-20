import Graph

namespace Scatter
namespace Graph

open Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : Graph V)

noncomputable def survive (S : Finset V) := G.remain univ S
noncomputable def score (S : Finset V) : ℤ := G.cc (G.survive S) - (S.card : ℤ)

def Opt (rule : Finset V → Prop) (s : ℤ) : Prop :=
  (∃ S, rule (G.survive S) ∧ G.score S = s) ∧
    ∀ S, rule (G.survive S) → G.score S ≤ s

def NIS := G.Opt G.Admissible
def VNS := G.Opt G.Cut

theorem survives (S : Finset V) (x : V) : x ∈ G.survive S ↔ ∀ y ∈ S, ¬G.near y x := by
  simp [survive,mem_remain]

theorem survive_empty : G.survive ∅ = univ := by ext; simp [survives]

theorem survive_insert (S : Finset V) (x : V) :
    G.survive (insert x S) = G.remain (G.survive S) {x} := by
  rw [survive,survive,← remain_union]
  simp

theorem survive_union (S T : Finset V) :
    G.survive (S ∪ T) = G.remain (G.survive S) T := G.remain_union _ _ _

theorem hasMax (rule : Finset V → Prop) (e : ∃ S, rule (G.survive S)) :
    ∃ s, G.Opt rule s := by
  obtain ⟨S,a⟩ := e
  let A := univ.filter (fun R : Finset V => rule (G.survive R))
  have m : S ∈ A := mem_filter.mpr ⟨mem_univ _,a⟩
  obtain ⟨R,v,h⟩ := exists_max_image A G.score ⟨_,m⟩
  exact ⟨_,⟨R,(mem_filter.mp v).2,rfl⟩,fun X s => h X (mem_filter.mpr ⟨mem_univ _,s⟩)⟩

variable {G} {a b : ℤ} {rule : Finset V → Prop}

theorem Opt.unique (e : G.Opt rule a) (f : G.Opt rule b) : a=b := by
  obtain ⟨S,s,rfl⟩ := e.1
  obtain ⟨T,t,rfl⟩ := f.1
  exact le_antisymm (f.2 _ s) (e.2 _ t)

theorem Opt.attain (e : G.Opt rule a) {S : Finset V} (legal : rule (G.survive S))
    (lo : a ≤ G.score S) : G.score S = a := le_antisymm (e.2 _ legal) lo

end Graph
end Scatter
