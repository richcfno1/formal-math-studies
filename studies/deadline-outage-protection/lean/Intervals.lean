import Cuts

/-! A gap separates the jobs into independent subproblems. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

def Block (I : Finset ℕ) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ∀ k, u ≤ k → k ≤ v → k ∈ I

def Windows (W : J → Finset ℕ) : Prop := ∀ j, Block (W j)

def inside (W : J → Finset ℕ) (I : Finset ℕ) := univ.filter (fun j => W j ⊆ I)

omit [Fintype J] in
theorem split_gap [DecidableEq J] (hw : Windows W) {S : Finset J} (h : ¬ Block (slots W S)) :
    ∃ L R : Finset J, L ⊂ S ∧ R ⊂ S ∧ Disjoint L R ∧ L ∪ R = S ∧
      Disjoint (slots W L) (slots W R) := by
  classical
  unfold Block at h
  push Not at h
  obtain ⟨u,hu,v,hv,k,uk,kv,hk⟩ := h
  obtain ⟨a,ha,ua⟩ := mem_biUnion.mp hu
  obtain ⟨c,hc,vc⟩ := mem_biUnion.mp hv
  let P := fun j => ∃ t ∈ W j, t ≤ k
  have pa : P a := ⟨u,ua,uk⟩
  have miss : ∀ j ∈ S, ∀ t ∈ W j, P j → t < k := by
    intro j hj t ht e
    obtain ⟨z,hz,lt⟩ := e
    exact lt_of_not_ge fun r => hk (mem_biUnion.mpr ⟨j,hj,hw j z hz t ht k lt r⟩)
  have pc : ¬ P c := fun e => kv.not_gt (miss c hc v vc e)
  refine ⟨S.filter P,S.filter (fun j => ¬P j), ?_,?_,?_,?_,?_⟩
  · exact ⟨filter_subset _ _, fun h => pc (mem_filter.mp (h hc)).2⟩
  · exact ⟨filter_subset _ _, fun h => (mem_filter.mp (h ha)).2 pa⟩
  · exact disjoint_left.mpr fun _ l r => (mem_filter.mp r).2 (mem_filter.mp l).2
  · ext j
    by_cases e : P j <;> simp [e]
  refine disjoint_left.mpr fun t l r => ?_
  obtain ⟨i,hi,ti⟩ := mem_biUnion.mp l
  obtain ⟨j,hj,tj⟩ := mem_biUnion.mp r
  exact (mem_filter.mp hj).2 ⟨t,tj,(miss i (mem_filter.mp hi).1 t ti (mem_filter.mp hi).2).le⟩

theorem interval_hall (hw : Windows W) :
    Feasible W E ↔ ∀ I, Block I → (inside W I).card ≤ (I \ E).card := by
  classical
  rw [hall]
  constructor
  · intro h I _
    refine (h (inside W I)).trans (card_le_card ?_)
    intro t ht
    obtain ⟨a,c⟩ := mem_sdiff.mp ht
    obtain ⟨j,hj,e⟩ := mem_biUnion.mp a
    exact mem_sdiff.mpr ⟨(mem_filter.mp hj).2 e,c⟩
  intro h S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : Block (slots W S)
    · refine (card_le_card ?_).trans (h _ e)
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, fun _ ht => mem_biUnion.mpr ⟨j,hj,ht⟩⟩
    obtain ⟨L,R,ls,rs,dis,eq,gap⟩ := split_gap hw e
    have bound := Nat.add_le_add (ih L ls) (ih R rs)
    rw [← eq,card_union_of_disjoint dis]
    have le : slots W (L ∪ R) \ E = (slots W L \ E) ∪ (slots W R \ E) := by
      rw [slots,union_biUnion,slots,slots,union_sdiff_distrib]
    rw [le,card_union_of_disjoint (gap.mono sdiff_subset sdiff_subset)]
    exact bound

theorem interval_test (hw : Windows W) :
    Robust W H b ↔ ∀ I, Block I → Demand I H (inside W I).card b := by
  constructor
  · exact fun h I hI => demand_iff.mpr fun E d c => (interval_hall hw).mp (h E d c) I hI
  exact fun h E d c => (interval_hall hw).mpr fun I hI => demand_iff.mp (h I hI) E d c

end Outage
