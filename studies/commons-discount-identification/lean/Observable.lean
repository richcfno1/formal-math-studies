import Identification

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

variable {I : Type} [Fintype I] {δ η : I → ℝ} {X Q : I → J → ℝ} {g : J → ℝ}
variable {L : Finset I}

def countRows (X : I → J → ℝ) (L : Finset I) := (L.image X).card

def valueSpan (X : I → J → ℝ) (c : J → ℝ) :=
  Submodule.span ℝ (Set.range (observed X c))

def premiumSpan (X : I → J → ℝ) (c : J → ℝ) :=
  Submodule.span ℝ (Set.range (fun i => observed X c i - c))

/-- Uses only known utility weights, the share table, and which agents are calibrated. -/
def RankTest (X : I → J → ℝ) (c : J → ℝ) (L : Finset I) : Prop :=
  valueSpan X c = ⊤ ∧
  (Fintype.card J ≤ countRows X L ∨
    (Fintype.card J < countRows X univ ∧
      ((premiumSpan X c = ⊤ ∧ L.Nonempty) ∨ 1 < countRows X L)))

theorem count_eq (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (L : Finset I) : countRows X L = (L.image δ).card := by
  have e (x) (h : x ∈ L.image X) : ∃ i ∈ L, X i = x := mem_image.mp h
  choose f hf he using e
  refine card_bij (fun x h => δ (f x h)) ?_ ?_ ?_
  · exact fun x h => mem_image_of_mem δ (hf x h)
  · intro x hx' y hy h
    exact (he _ hx').symm.trans (((duplicate_iff hA hc hδ hx _ _).mpr h).trans (he _ hy))
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact ⟨_,mem_image_of_mem X hi,(duplicate_iff hA hc hδ hx _ i).mp (he _ _)⟩

theorem span_eq_frame (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) : valueSpan X c = frame A c (support δ) := by
  unfold valueSpan frame
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,support_mem δ i,(observe_probe hA hc hδ hx i).symm⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact ⟨i,observe_probe hA hc hδ hx i⟩

theorem premium_eq_range (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hspan : valueSpan X c = ⊤) :
    premiumSpan X c = LinearMap.range A := by
  have eq (i : I) : observed X c i - c = δ i • A (observed X c i) :=
    sub_eq_iff_eq_add'.mpr (((nash_observed hA hc hδ).mp hx).2 i)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change observed X c i - c ∈ LinearMap.range A
    rw [eq]
    exact Submodule.smul_mem _ _ ⟨_,rfl⟩
  · have h : valueSpan X c ≤ (premiumSpan X c).comap A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply (Submodule.smul_mem_iff (premiumSpan X c) (hδ i).1.ne').mp
      rw [← eq]
      exact Submodule.subset_span ⟨i,rfl⟩
    rintro _ ⟨v,rfl⟩
    exact h (show v ∈ valueSpan X c by rw [hspan]; trivial)

theorem data_only (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) :
    Identified A g c X δ L ↔ RankTest X c L := by
  have he (h : valueSpan X c = ⊤) : RankTest X c L ↔ Enough A (support δ) (L.image δ) := by
    simp only [RankTest,h,true_and,Enough,count_eq hA hc hδ hx, support, image_nonempty,
      premium_eq_range hA hc hδ hx h, LinearMap.range_eq_top, LinearMap.injective_iff_surjective]
  constructor
  · intro hi
    have hr := (identified_iff_rigid hA hc hδ hx).mp hi
    have h : valueSpan X c = ⊤ := by
      rw [span_eq_frame hA hc hδ hx]
      exact rigid_spans hc (anchor_subset L δ) hr
    exact (he h).mpr (((identification hA hc hδ hx).mp hi).2)
  · intro hr
    apply (identification hA hc hδ hx).mpr
    exact ⟨frame_forces_cyclic hA (support_valid hδ)
      ((span_eq_frame hA hc hδ hx).symm.trans hr.1), (he hr.1).mp hr⟩

end Commons
