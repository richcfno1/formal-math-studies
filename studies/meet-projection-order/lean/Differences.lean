import Base

/-! # Minimal differences for the hitting criterion -/

namespace MeetProjection
open Finset

variable {ι : Type} [DecidableEq ι] {Λ : Type}

/-- The points of s have identical incidence columns in F. -/
def Twins (F : Finset (Finset ι)) (s : Finset ι) : Prop :=
  ∀ t ∈ F, ∀ i ∈ s, ∀ j ∈ s, i ∈ t → j ∈ t

def Separates (F : Finset (Finset ι)) : Prop :=
  ∀ i j, (∀ t ∈ F, i ∈ t ↔ j ∈ t) → i = j

/-- Require the join to be legal and preserve the output label under the meet. -/
def Preserves (F : Finset (Finset ι)) (L : Finset ι → Λ) (z x : Finset ι) : Prop :=
  z ∪ x ∈ F ∧ L (z ∩ x) = L z

/-- It suffices to test differences contained in one class of identical columns. -/
theorem test_twins {D F : Finset (Finset ι)} {A : Finset ι} (L : Finset ι → Λ)
    (hs : Stable D F)
    (small : ∀ z ∈ D, ∀ x ∈ F, z ∩ A ⊆ x ∩ A → Twins F (z \ x) → Preserves F L z x)
    (z : Finset ι) (hz : z ∈ D) (x : Finset ι) (hx : x ∈ F) (ha : z ∩ A ⊆ x ∩ A) :
    Preserves F L z x := by
  suffices aux : ∀ s : Finset ι, ∀ v ∈ D, ∀ u ∈ F, v ∩ A ⊆ u ∩ A →
      v \ u = s → Preserves F L v u from aux _ z hz x hx ha rfl
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro v hv u hu hsub he
    subst s
    by_cases h : Twins F (v \ u)
    · exact small _ hv _ hu hsub h
    unfold Twins at h
    push Not at h
    obtain ⟨t, ht, i, hi, j, hj, hit, hjt⟩ := h
    obtain ⟨hiv, hiu⟩ := mem_sdiff.mp hi
    have hi' : i ∈ v ∩ t := mem_inter.mpr ⟨hiv, hit⟩
    have left : (v ∩ t) \ u ⊂ v \ u := by
      refine (ssubset_iff_of_subset ?_).mpr ⟨j, hj, fun hj' =>
        hjt (mem_inter.mp (mem_sdiff.mp hj').1).2⟩
      intro k hk
      exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hk).1).1, (mem_sdiff.mp hk).2⟩
    have hnew : (v ∩ t) ∪ u ∈ F :=
      (ih _ left _ (hs _ hv _ ht) _ hu (fun _ hk => hsub
        (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hk).1).1, (mem_inter.mp hk).2⟩)) rfl).1
    let w := (v ∩ t) ∪ u
    have huw : u ⊆ w := subset_union_right
    have right : v \ w ⊂ v \ u := by
      refine (ssubset_iff_of_subset ?_).mpr ⟨i, hi, fun hiw =>
        (mem_sdiff.mp hiw).2 (mem_union.mpr (Or.inl hi'))⟩
      intro k hk
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1, fun hku => (mem_sdiff.mp hk).2 (huw hku)⟩
    obtain ⟨hjw, hlw⟩ := ih _ right _ hv _ hnew
      (fun _ hk => inter_subset_inter huw (Subset.refl A) (hsub hk)) rfl
    have mid : (v ∩ w) \ u ⊂ v \ u := by
      refine (ssubset_iff_of_subset ?_).mpr ⟨j, hj, ?_⟩
      · intro k hk
        exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hk).1).1, (mem_sdiff.mp hk).2⟩
      intro hj'
      rcases mem_union.mp (mem_inter.mp (mem_sdiff.mp hj').1).2 with h | h
      · exact hjt (mem_inter.mp h).2
      · exact (mem_sdiff.mp hj).2 h
    have hm := (ih _ mid _ (hs _ hv _ hnew) _ hu (fun _ hk => hsub
      (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hk).1).1, (mem_inter.mp hk).2⟩)) rfl).2
    have heq : v ∪ w = v ∪ u := by
      unfold w
      rw [← union_assoc, union_eq_left.mpr inter_subset_left]
    rw [heq] at hjw
    rw [inter_assoc, inter_eq_right.mpr huw] at hm
    exact ⟨hjw, hm.trans hlw⟩

/-- Points that occur as a singleton difference causing a missing union. -/
def Necessary (D F : Finset (Finset ι)) (i : ι) : Prop :=
  ∃ z ∈ D, ∃ x ∈ F, z \ x = {i} ∧ z ∪ x ∉ F

/-- For separating inputs the singleton witnesses describe the unique least
set of coordinates satisfying the hitting condition. -/
theorem hits_iff_singletons {D F : Finset (Finset ι)} (hs : Stable D F)
    (hsep : Separates F) (A : Finset ι) :
    Hits D F A ↔ ∀ i, Necessary D F i → i ∈ A := by
  constructor
  · rintro h i ⟨z, hz, x, hx, he, hn⟩
    obtain ⟨j, hj, hjz, hjx⟩ := h _ hz _ hx hn
    have : j ∈ z \ x := mem_sdiff.mpr ⟨hjz, hjx⟩
    rw [he, mem_singleton] at this
    exact this ▸ hj
  intro hh
  apply (admissible_iff_hits D F A).mp
  have small : ∀ z ∈ D, ∀ x ∈ F, z ∩ A ⊆ x ∩ A → Twins F (z \ x) →
      Preserves F (fun _ => ()) z x := by
    intro z hz x hx hsub ht
    refine ⟨?_, rfl⟩
    by_contra hn
    have hne : (z \ x).Nonempty := by
      by_contra h0
      have hzx := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h0)
      exact hn ((union_eq_right.mpr hzx).symm ▸ hx)
    obtain ⟨i, hi⟩ := hne
    have he : z \ x = {i} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hi, ?_⟩
      intro j hj
      exact hsep _ _ fun t hmem =>
        ⟨ht t hmem j hj i hi, ht t hmem i hi j hj⟩
    have hia := hh i ⟨z, hz, x, hx, he, hn⟩
    exact (mem_sdiff.mp hi).2 (mem_inter.mp
      (hsub (mem_inter.mpr ⟨(mem_sdiff.mp hi).1, hia⟩))).1
  exact fun z hz x hx hsub => (test_twins _ hs small z hz x hx hsub).1

end MeetProjection
