import Witness

namespace Scatter
namespace Wheels

open Finset
open scoped Classical

variable {b m : ℕ}

theorem three : ∀ z : Pos, ∃ x y : Pos, close z x ∧ close z y ∧ z ≠ x ∧ z ≠ y ∧ x ≠ y := by
  decide

theorem budget {S : Finset (Vertex b m)} (hm : 0 < m) (cut : (fan b m).Cut ((fan b m).survive S)) :
    ((fan b m).survive S).card+3 ≤ 6*m := by
  obtain ⟨a,t⟩ := Graph.used (connected b m) (incomplete b hm) cut
  have non : S.Nonempty := ⟨a,t⟩
  rcases a with j|⟨i,z⟩
  · exact (no_hub cut.1 j t).elim
  let T := (fan b m).survive S
  let H : Finset (Vertex b m) := univ.image hub
  have hc : H.card=b+1 := by
    have inj : Function.Injective (hub (m:=m) (b:=b)) := by
      intro x y
      simp [hub]
    rw [show H = univ.image hub by rfl,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have d : Disjoint T H := by
    apply disjoint_left.mpr
    intro u hu v
    obtain ⟨a,_,rfl⟩ := mem_image.mp v
    exact hub_destroyed non a hu
  obtain ⟨x,y,a,c,p,q,r⟩ := three z
  have missing (u : Pos) (h : close z u) :
      site i u ∈ (univ : Finset (Vertex b m)) \ (T ∪ H) := by
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    intro e
    rcases mem_union.mp e with s|s
    · exact ((fan b m).survives _ _).mp s _ t ((same _ _ _ _).mpr ⟨rfl,h⟩)
    · obtain ⟨_,_,f⟩ := mem_image.mp s
      cases f
  have g := Graph.drop_three (a:=site i z) (b:=site i x) (c:=site i y) (subset_univ (T ∪ H))
    (by simpa [site] using p) (by simpa [site] using q) (by simpa [site] using r)
    (missing _ (Or.inl (rfl : z=z))) (missing _ a) (missing _ c)
  rw [card_union_of_disjoint d,hc,card_univ,size] at g
  change T.card+3 ≤ _
  omega

theorem vns (b : ℕ) (hm : 2 ≤ m) : (fan b m).VNS ((m:ℤ)-1) := by
  have pos : 0 < m := by omega
  have cap : ∀ S, (fan b m).Cut ((fan b m).survive S) → (fan b m).score S ≤ (m:ℤ)-1 := by
    intro S cut
    have := Graph.gain (nis b pos) S cut.1
    have := budget pos cut
    omega
  let i : Fin m := ⟨0,pos⟩
  let j : Fin m := ⟨1,by omega⟩
  let S : Finset (Vertex b m) := {site i 0}
  have non : S.Nonempty := singleton_nonempty _
  have safe (v : Fin m) : site v 3 ∈ (fan b m).survive S := by
    apply ((fan b m).survives _ _).mpr
    intro x a n
    have e : x=site i 0 := mem_singleton.mp a
    subst x
    exact (by decide : ¬close 0 3) ((same _ _ _ _).mp n).2
  have legal : (fan b m).Cut ((fan b m).survive S) := by
    refine ⟨⟨_,safe i⟩,Or.inl ?_⟩
    intro con
    have e : i=j := branch non i (con _ (safe i) _ (safe j))
    exact absurd (congrArg Fin.val e) (by decide : (0:ℕ) ≠ 1)
  have surv : strip b m 3 ⊆ (fan b m).survive S := by
    intro v mv
    obtain ⟨u,_,rfl⟩ := mem_image.mp mv
    exact safe u
  have lo := strip_rep non surv
  refine ⟨⟨S,legal,le_antisymm (cap _ legal) ?_⟩,cap⟩
  have one : S.card = 1 := card_singleton _
  unfold Graph.score
  omega

theorem sharp (hm : 2 ≤ m) :
    (fan 0 m).NIS (-(m:ℤ)) ∧ (fan 0 m).VNS ((m:ℤ)-1) ∧
    (Fintype.card (Vertex 0 m)-2)/3=2*m-1 := by
  rw [size]
  exact ⟨nis _ (by omega),vns _ hm,by omega⟩

end Wheels
end Scatter
