import Detectors

namespace Detect
namespace Graph

open Finset

variable {V : Type} [DecidableEq V] {G : Graph V} {S : Finset V}

theorem Sparse.dominated (d : G.Sparse S) (c : G.Cubic) (x : V) :
    2 ≤ (G.seen S x).card := by
  have e : (G.N x \ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ma b mb
    have u := mem_sdiff.mp ma
    have v := mem_sdiff.mp mb
    exact d u.2 v.2 (.short u.1 v.1)
  have z := card_sdiff_add_card_inter (G.N x) S
  rw [c] at z
  unfold seen
  omega

theorem missing (c : G.Cubic) (l : G.Linear) {x y : V} (ne : x ≠ y)
    (h : (G.diff S x y).card < 2) : ∃ a, a ∈ G.N x ∧ a ∉ G.N y ∧ a ∉ S := by
  by_contra! e
  have sub : G.N x \ G.N y ⊆ G.diff S x y := by
    intro a ma
    have p := mem_sdiff.mp ma
    exact (G.mem_diff _ _ _ _).mpr ⟨p.1,e _ p.1 p.2,p.2⟩
  have := card_le_card sub
  have := l ne
  have z := card_sdiff_add_card_inter (G.N x) (G.N y)
  rw [c] at z
  omega

theorem Sparse.det (d : G.Sparse S) (c : G.Cubic) (l : G.Linear) : G.DET S := by
  refine ⟨d.dominated c,?_⟩
  intro x y ne
  by_contra! bad
  obtain ⟨a,ax,ay,m⟩ := missing c l ne bad.1
  obtain ⟨b,by',_,n⟩ := missing c l ne.symm bad.2
  by_cases common : (G.N x ∩ G.N y).Nonempty
  · obtain ⟨z,h⟩ := common
    have h' := mem_inter.mp h
    have eq := d m n ⟨x,z,y,ax,h'.1,h'.2,by'⟩
    exact ay (eq ▸ by')
  · have sub : G.seen S x ⊆ G.diff S x y := by
      intro z hz
      have e := mem_inter.mp hz
      exact (G.mem_diff _ _ _ _).mpr ⟨e.1,e.2,fun t => common ⟨z,mem_inter.mpr ⟨e.1,t⟩⟩⟩
    exact not_lt.mpr ((d.dominated c x).trans (card_le_card sub)) bad.1

theorem characterization (c : G.Cubic) :
    G.DET S ↔ G.Linear ∧ G.Sparse S :=
  ⟨fun h => ⟨h.linear c,h.sparse c⟩,fun h => h.2.det c h.1⟩

theorem permitted [Fintype V] (c : G.Cubic) : G.Permits ↔ G.Linear := by
  constructor
  · rintro ⟨S,h⟩
    exact h.linear c
  · intro h
    exact ⟨univ,(characterization c).mpr ⟨h,fun a _ m => (m (mem_univ a)).elim⟩⟩

end Graph
end Detect
