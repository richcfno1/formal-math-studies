import Scores

namespace Scatter
namespace Graph

open Finset
open scoped Classical

variable {V : Type} {G : Graph V} {U T : Finset V} {x z : V}

theorem components_mono (sub : U ⊆ T) (meet : ∀ x ∈ T, ∃ y ∈ U, G.Reach T x y) :
    G.cc T ≤ G.cc U := by
  have lift (a : ↥(G.reps T)) : ∃ b : ↥(G.reps U), G.Reach T a.val b.val := by
    obtain ⟨y,m,h⟩ := meet _ ((G.reps_pack T).sub a.property)
    obtain ⟨b,t,e⟩ := G.representatives U y m
    exact ⟨⟨b,t⟩,h.trans (e.mono sub)⟩
  choose f hf using lift
  have inj : Function.Injective f := by
    intro a b e
    have s := hf a
    rw [e] at s
    exact Subtype.ext ((G.reps_pack T).sep a.property b.property (s.trans (hf b).symm))
  simpa only [cc,Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem remaining {y : V} : y ∈ G.remain T {x} ↔ y ∈ T ∧ ¬G.near x y := by
  simp [mem_remain]

theorem save_component (reach : G.Reach T x z) (far : ¬G.near x z) :
    G.cc T ≤ G.cc (G.remain T {x}) := by
  apply components_mono (G.remain_sub _ _)
  intro y m
  by_cases a : G.near x y
  · exact ⟨z,remaining.mpr ⟨reach.ends.2,far⟩,
      (Reach.edge m reach.ends.1 (G.symm a)).trans reach⟩
  · exact ⟨y,remaining.mpr ⟨m,a⟩,.stay m⟩

theorem induced_path (h : ¬G.Cluster T) :
    ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, G.near x y ∧ G.near y z ∧ ¬G.near x z := by
  by_contra! no
  apply h
  intro x z reach
  induction reach with
  | stay => exact G.refl _
  | step e n m ih => exact no _ e.ends.1 _ e.ends.2 _ m ih n

noncomputable def active (G : Graph V) (T : Finset V) :=
  T.filter (fun x => ∃ y ∈ T, G.adj x y)

theorem active_mono (G : Graph V) (sub : U ⊆ T) : G.active U ⊆ G.active T := by
  intro a m
  obtain ⟨h,b,t,e⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨sub h,b,sub t,e⟩

theorem drop_three [DecidableEq V] {a b c : V} (sub : U ⊆ T)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : a ∈ T \ U) (i : b ∈ T \ U) (j : c ∈ T \ U) : U.card+3 ≤ T.card := by
  have s : ({a,b,c} : Finset V) ⊆ T \ U := insert_subset h (insert_subset i (singleton_subset_iff.mpr j))
  have e := card_le_card s
  simp [ab,ac,bc] at e
  have := card_sdiff_add_card_eq_card sub
  omega

theorem lost {a y : V} (m : y ∈ G.active T) (n : G.near a y) :
    y ∈ G.active T \ G.active (G.remain T {a}) :=
  mem_sdiff.mpr ⟨m,fun t => (remaining.mp (mem_filter.mp t).1).2 n⟩

theorem move (h : ¬G.Cluster T) :
    ∃ x, (G.remain T {x}).Nonempty ∧ G.cc T ≤ G.cc (G.remain T {x}) ∧
      (G.active (G.remain T {x})).card+3 ≤ (G.active T).card := by
  obtain ⟨x,a,y,b,z,c,xy,yz,far⟩ := induced_path h
  have reach : G.Reach T x z := .step (.edge a b xy) yz c
  have ne₁ : x ≠ y := by rintro rfl; contradiction
  have ne₂ : x ≠ z := by rintro rfl; exact far (G.refl _)
  have ne₃ : y ≠ z := by rintro rfl; contradiction
  have ma : x ∈ G.active T := mem_filter.mpr ⟨a,y,b,ne₁,xy⟩
  have mb : y ∈ G.active T := mem_filter.mpr ⟨b,x,a,Ne.symm ne₁,G.symm xy⟩
  have mc : z ∈ G.active T := mem_filter.mpr ⟨c,y,b,Ne.symm ne₃,G.symm yz⟩
  by_cases extra : ∃ w ∈ T, G.adj x w ∧ y ≠ w
  · obtain ⟨w,m,⟨xw,n⟩,yw⟩ := extra
    have mw : w ∈ G.active T := mem_filter.mpr ⟨m,x,a,Ne.symm xw,G.symm n⟩
    exact ⟨x,⟨z,remaining.mpr ⟨c,far⟩⟩,save_component reach far,
      drop_three (G.active_mono (G.remain_sub _ _)) ne₁ xw yw
        (lost ma (G.refl _)) (lost mb xy) (lost mw n)⟩
  · have far' : ¬G.near z x := fun n => far (G.symm n)
    have inactive : x ∉ G.active (G.remain T {z}) := by
      intro t
      obtain ⟨_,w,u,d⟩ := mem_filter.mp t
      have i := remaining.mp u
      exact extra ⟨w,i.1,d,by rintro rfl; exact i.2 (G.symm yz)⟩
    exact ⟨z,⟨x,remaining.mpr ⟨a,far'⟩⟩,save_component reach.symm far',
      drop_three (G.active_mono (G.remain_sub _ _)) ne₁ ne₂ ne₃
        (mem_sdiff.mpr ⟨ma,inactive⟩) (lost mb (G.symm yz)) (lost mc (G.refl _))⟩

end Graph
end Scatter
