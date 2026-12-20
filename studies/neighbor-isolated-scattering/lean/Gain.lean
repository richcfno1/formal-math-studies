import Move

namespace Scatter
namespace Graph

open Finset
open scoped Classical

variable {V : Type} {G : Graph V}

theorem repair (T : Finset V) (a : T.Nonempty) :
    ∃ S : Finset V, G.Admissible (G.remain T S) ∧ G.cc T ≤ G.cc (G.remain T S) ∧
      3*S.card ≤ (G.active T).card := by
  by_cases c : G.Cluster T
  · exact ⟨∅,by simpa [remain] using (show G.Admissible T from ⟨a,c⟩),by simp [remain],by simp⟩
  · obtain ⟨x,t,h,drop⟩ := move c
    obtain ⟨S,b,d,e⟩ := repair _ t
    refine ⟨{x} ∪ S,?_,?_,?_⟩
    · rwa [remain_union]
    · rw [remain_union]
      exact h.trans d
    · have z := card_union_le {x} S
      rw [card_singleton] at z
      omega
termination_by (G.active T).card
decreasing_by omega

variable [Fintype V]

theorem exists_values (inc : ¬G.Clique univ) :
    ∃ s v, G.NIS s ∧ G.VNS v := by
  have non : (univ : Finset V).Nonempty := by
    by_contra e
    exact inc (fun x hx => (e ⟨x,hx⟩).elim)
  obtain ⟨S,a,_⟩ := repair (G:=G) univ non
  obtain ⟨s,p⟩ := G.hasMax G.Admissible ⟨S,a⟩
  obtain ⟨v,q⟩ := G.hasMax G.Cut ⟨S,a.cut⟩
  exact ⟨s,v,p,q⟩

theorem lower {s : ℤ} (inc : ¬G.Clique univ) (a : G.NIS s) :
    3 ≤ 3*s + Fintype.card V := by
  have non : (univ : Finset V).Nonempty := by
    by_contra e
    exact inc (fun x hx => (e ⟨x,hx⟩).elim)
  obtain ⟨S,b,c,d⟩ := repair (G:=G) univ non
  have pos : 0 < G.cc univ := by
    obtain ⟨x,hx⟩ := non
    obtain ⟨y,hy,_⟩ := G.representatives univ x hx
    exact card_pos.mpr ⟨y,hy⟩
  have h := a.2 S b
  have := card_le_univ (G.active univ)
  unfold score survive at h
  omega

theorem gain {s : ℤ} (a : G.NIS s) (S : Finset V) (non : (G.survive S).Nonempty) :
    3*(G.score S-s) ≤ (G.survive S).card := by
  obtain ⟨T,b,c,d⟩ := repair (G:=G) _ non
  rw [← survive_union] at b c
  have h := a.2 _ b
  have := card_union_le S T
  have ha : (G.active (G.survive S)).card ≤ (G.survive S).card := card_filter_le _ _
  unfold score at h ⊢
  omega

omit [Fintype V] in
theorem neighbor {T : Finset V} {x y : V} (path : G.Reach T x y) (ne : x ≠ y) :
    ∃ z, G.adj x z := by
  induction path with
  | stay => contradiction
  | @step v _ _ n _ ih =>
    by_cases e : x=v
    · subst v
      exact ⟨_,ne,n⟩
    · exact ih e

theorem used {S : Finset V} (con : G.Connected univ) (inc : ¬G.Clique univ)
    (cut : G.Cut (G.survive S)) : S.Nonempty := by
  by_contra e
  rw [not_nonempty_iff_eq_empty.mp e,survive_empty] at cut
  exact cut.2.elim (fun h => h con) inc

theorem gap {s v : ℤ} (con : G.Connected univ) (inc : ¬G.Clique univ)
    (a : G.NIS s) (b : G.VNS v) :
    s ≤ v ∧ 3*(v-s)+2 ≤ Fintype.card V := by
  constructor
  · obtain ⟨S,u,rfl⟩ := a.1
    exact b.2 S u.cut
  obtain ⟨S,cut,rfl⟩ := b.1
  obtain ⟨x,hx⟩ := used con inc cut
  obtain ⟨y,hy⟩ := cut.1
  have ny := (G.survives S y).mp hy x hx
  obtain ⟨z,ne,n⟩ := neighbor (con x (mem_univ _) y (mem_univ _))
    (by rintro rfl; exact ny (G.refl _))
  have sub : G.survive S ⊆ univ := subset_univ _
  have large : 1 < (univ \ G.survive S).card := by
    apply one_lt_card.mpr
    refine ⟨x,mem_sdiff.mpr ⟨mem_univ _,?_⟩,z,mem_sdiff.mpr ⟨mem_univ _,?_⟩,ne⟩
    · exact fun m => (G.survives S x).mp m x hx (G.refl x)
    · exact fun m => (G.survives S z).mp m x hx n
  have eq := card_sdiff_add_card_eq_card sub
  rw [card_univ] at eq
  have := gain a S cut.1
  omega

end Graph
end Scatter
