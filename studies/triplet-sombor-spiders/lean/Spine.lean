import Value

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}

namespace Rooted

variable (R : Rooted G)

def tips := G.neighborFinset R.root \ R.active
def spine := R.tipsᶜ

theorem onTip : x ∈ R.tips ↔ G.Adj R.root x ∧ G.degree x=1 := by
  rw [tips,mem_sdiff,mem_neighborFinset,R.onActive]
  constructor
  · rintro ⟨a,b⟩
    have := R.count a.ne.symm
    exact ⟨a,by by_contra v; exact b ⟨a,by omega⟩⟩
  rintro ⟨a,b⟩
  exact ⟨a,fun k => by have := k.2; omega⟩

theorem onSpine : x ∈ R.spine ↔ x ∉ R.tips := mem_compl

theorem tipEnd (a : x ∈ R.tips) : G.Adj x y ↔ y=R.root := by
  obtain ⟨e,f⟩ := R.onTip.mp a
  rw [← card_neighborFinset_eq_degree] at f
  obtain ⟨v,h⟩ := card_eq_one.mp f
  have p := (mem_neighborFinset _ _ _).mpr e.symm
  rw [h,mem_singleton] at p
  rw [← mem_neighborFinset,h,mem_singleton,p]

theorem ancestor (n : x ≠ R.root) : R.par x ∈ R.spine := by
  rw [R.onSpine]
  exact fun a => n ((R.tipEnd a).mp (R.back x n).1.symm)

theorem linear (a : R.active.card=1) (clean : ∀ x, x ≠ R.root → G.degree x ≤ 2)
    (s : x ∈ R.spine) (t : y ∈ R.spine) (b : x ≠ R.root) (c : y ≠ R.root)
    (e : R.par x=R.par y) : x=y := by
  by_cases h : R.par y=R.root
  · have o (w : V) (u : w ∈ R.spine) (v : w ≠ R.root) (k : R.par w=R.root) : w ∈ R.active := by
      by_contra z
      apply R.onSpine.mp u
      exact mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (by rw [← k]; exact (R.back w v).1.symm),z⟩
    exact card_le_one.mp a.le x (o x s b (e.trans h)) y (o y t c h)
  have p : (R.kids (R.par y)).card ≤ 1 := by
    have := R.count h
    have := clean _ h
    omega
  exact card_le_one.mp p x (R.kid.mpr ⟨b,e⟩) y (R.kid.mpr ⟨c,rfl⟩)

theorem level (a : R.active.card=1) (clean : ∀ x, x ≠ R.root → G.degree x ≤ 2)
    {x y : V} (s : x ∈ R.spine) (t : y ∈ R.spine)
    (e : G.dist x R.root=G.dist y R.root) : x=y := by
  by_cases b : x=R.root
  · rw [b,dist_self] at e
    exact b.trans (R.tree.connected.dist_eq_zero_iff.mp e.symm).symm
  by_cases c : y=R.root
  · rw [c,dist_self] at e
    exact (R.tree.connected.dist_eq_zero_iff.mp e).trans c.symm
  apply R.linear a clean s t b c
  exact level a clean (R.ancestor b) (R.ancestor c) (by
    have := (R.back x b).2
    have := (R.back y c).2
    omega)
termination_by G.dist x R.root
decreasing_by have := (R.back x b).2; omega

theorem spineStep (a : R.active.card=1) (clean : ∀ x, x ≠ R.root → G.degree x ≤ 2)
    (s : x ∈ R.spine) (e : G.dist x R.root+1=G.dist y R.root) : G.Adj x y := by
  have n : y ≠ R.root := by rintro rfl; rw [dist_self] at e; omega
  have f : x=R.par y := R.level a clean s (R.ancestor n) (by have := (R.back y n).2; omega)
  rw [f]
  exact (R.back y n).1.symm

theorem along (a : R.active.card=1) (clean : ∀ x, x ≠ R.root → G.degree x ≤ 2)
    (s : x ∈ R.spine) (t : y ∈ R.spine) :
    G.Adj x y ↔ G.dist x R.root+1=G.dist y R.root ∨ G.dist y R.root+1=G.dist x R.root := by
  constructor
  · intro e
    have z := R.tree.dist_eq_dist_add_one_of_adj R.root e
    rw [dist_comm (u:=R.root),dist_comm (u:=R.root)] at z
    omega
  rintro (k|k)
  · exact R.spineStep a clean s k
  exact (R.spineStep a clean t k).symm

theorem below {x : V} (s : x ∈ R.spine) :
    range (G.dist x R.root+1) ⊆ R.spine.image (fun y => G.dist y R.root) := by
  intro i j
  rw [mem_range] at j
  by_cases v : i=G.dist x R.root
  · exact mem_image.mpr ⟨x,s,v.symm⟩
  have b : x ≠ R.root := by rintro rfl; rw [dist_self] at j v; omega
  have z := (R.back x b).2
  exact below (R.ancestor b) (mem_range.mpr (by omega))
termination_by G.dist x R.root
decreasing_by have := (R.back x b).2; omega

theorem tipCount (a : R.active.card=1) : R.tips.card+1=G.degree R.root := by
  have t : R.active ⊆ G.neighborFinset R.root := filter_subset _ _
  have i := card_sdiff_add_card_eq_card t
  rw [a,card_neighborFinset_eq_degree] at i
  exact i

theorem depth (a : R.active.card=1) (s : x ∈ R.spine) :
    G.dist x R.root ≤ Fintype.card V-G.degree R.root := by
  have k := (card_le_card (R.below s)).trans card_image_le
  rw [card_range,spine,card_compl] at k
  have := R.tipCount a
  omega

end Rooted

end
end Spider
