import SquareHarris
import LowSet

/-! # Concentration on a single pair of free coordinates

The support of a basin records all the coordinates that can vary.
A two-point support covers both three-element and four-element basins.
All quantities in the estimates are unnormalised counts. -/

namespace Trigger

open Finset

variable {α : Type} [LinearOrder α] {V : Finset α} {B : Finset (Finset α)}

def moving (V : Finset α) (B : Finset (Finset α)) (y : Finset α) : Finset α :=
  (basin V B (coreRow B y)).biUnion id

def pairRegion (V : Finset α) (B : Finset (Finset α)) : Finset (Finset α) :=
  (Up V B).filter fun y => (moving V B y).card = 2

def pairGroup (V : Finset α) (B K : Finset (Finset α)) : Finset (Finset α) :=
  (pairRegion V B).filter fun y => moving V B y ∈ K

theorem moving_sub (V : Finset α) (B : Finset (Finset α)) (y : Finset α) :
    moving V B y ⊆ V :=
  biUnion_subset.mpr fun _ hz => mem_powerset.mp (mem_filter.mp hz).1

theorem moving_mono (hu : UC B) {y t : Finset α} (hy : y ∈ Up V B) (h : y ⊆ t) :
    moving V B t ⊆ moving V B y := by
  intro i hi
  obtain ⟨z,hz,hi⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨z,basin_mono hu hy h hz,hi⟩

theorem moving_singleton (hb : B ⊆ V.powerset) (hu : UC B) {y : Finset α} {i : α}
    (hy : y ∈ Up V B) (hi : i ∈ moving V B y) : {i} ∈ basin V B (coreRow B y) := by
  obtain ⟨z,hz,hi⟩ := mem_biUnion.mp hi
  exact (basin_data hb (core_mem hu hy)).2.2 z hz _ (singleton_subset_iff.mpr hi)

theorem moving_count (V : Finset α) (B : Finset (Finset α)) (y : Finset α) :
    (basin V B (coreRow B y)).card ≤ 2 ^ (moving V B y).card := by
  rw [← card_powerset]
  exact card_le_card fun z hz => mem_powerset.mpr fun _ hi => mem_biUnion.mpr ⟨z,hz,hi⟩

theorem pair_disjoint (hb : B ⊆ V.powerset) (hu : UC B) :
    Disjoint (pairRegion V B) (lowSet V B 2) := by
  refine disjoint_left.mpr fun y hy hl => ?_
  obtain ⟨hy,hc⟩ := mem_filter.mp hy
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp (show 1 < (moving V B y).card by omega)
  have ha := moving_singleton hb hu hy hi
  have hb' := moving_singleton hb hu hy hj
  have hz := (basin_data hb (core_mem hu hy)).2.2 _ ha ∅ (empty_subset _)
  have hsub : {∅,{i},{j}} ⊆ basin V B (coreRow B y) := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hz,ha,hb'⟩
  have h := (card_le_card hsub).trans (mem_filter.mp hl).2
  simp [hne] at h

/-- Passing to a larger set preserves the exact pair or drops the basin
into the first two size levels. -/
theorem pair_upper (hu : UC B) (V : Finset α) (K : Finset (Finset α)) :
    upperOn V (pairGroup V B K ∪ lowSet V B 2) := by
  intro y hy t ht hyt
  rcases mem_union.mp hy with hy|hy
  · obtain ⟨hy,hk⟩ := mem_filter.mp hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    have ht' := up_upper V B _ hy _ ht hyt
    have hsub := moving_mono hu hy hyt
    by_cases he : 2 ≤ (moving V B t).card
    · have heq := eq_of_subset_of_card_le hsub (hc.le.trans he)
      refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ht',?_⟩,?_⟩)
      · rwa [heq]
      · rwa [heq]
    · have hpow := Nat.pow_le_pow_right (show 0 < 2 by decide)
        (show (moving V B t).card ≤ 1 by omega)
      exact mem_union_right _ (mem_filter.mpr ⟨ht',(moving_count V B t).trans hpow⟩)
  · exact mem_union_right _ (low_upper hu V 2 _ hy _ ht hyt)

/-- The Harris estimate applies to any grouping by exact pairs. -/
theorem pair_partition (hb : B ⊆ V.powerset) (hu : UC B) (K : Finset (Finset α)) :
    let s : ℝ := (pairRegion V B).card
    let p : ℝ := (lowSet V B 2).card
    let c : ℝ := (pairGroup V B K).card
    c * (s - c) ≤ p * ((2:ℝ)^V.card - p - s) := by
  let L := lowSet V B 2
  let G := pairGroup V B K
  let H := pairGroup V B (V.powerset \ K)
  have hg : G ⊆ pairRegion V B := filter_subset _ _
  have hh : H ⊆ pairRegion V B := filter_subset _ _
  have hsub : pairRegion V B ⊆ V.powerset := (filter_subset _ _).trans (filter_subset _ _)
  have hl : L ⊆ V.powerset := (filter_subset _ _).trans (filter_subset _ _)
  have he : H = pairRegion V B \ G := by
    ext y
    simp [H,G,pairGroup,mem_powerset,moving_sub]
    tauto
  have hcount : (H.card:ℝ) + G.card = (pairRegion V B).card := by
    rw [he]
    exact_mod_cast card_sdiff_add_card_eq_card hg
  have hcut : (G ∪ L) ∩ (H ∪ L) = L := by
    rw [he]
    ext
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have ht := harris_cube (union_subset (hg.trans hsub) hl) (union_subset (hh.trans hsub) hl)
    (pair_upper hu V K) (pair_upper hu V (V.powerset \ K))
  rw [hcut,card_union_of_disjoint ((pair_disjoint hb hu).mono_left hg),
    card_union_of_disjoint ((pair_disjoint hb hu).mono_left hh),Nat.cast_add,Nat.cast_add] at ht
  change (G.card:ℝ) * ((pairRegion V B).card - (G.card:ℝ)) ≤
    (L.card:ℝ) * ((2:ℝ)^V.card - L.card - (pairRegion V B).card)
  rw [← hcount]
  linarith only [ht]

theorem pair_gap {s p N c : ℝ} (h : 9 * (p * (N - p - s)) < 2 * s ^ 2)
    (hc : c * (s - c) ≤ p * (N - p - s)) : 3 * c < s ∨ 2 * s < 3 * c := by
  by_contra! hh
  linarith only [h,hc,mul_nonneg (sub_nonneg.mpr hh.1) (sub_nonneg.mpr hh.2)]

/-- If the middle third is excluded for every partition, a single pair
accounts for more than two thirds of the entire two-point region. -/
theorem pair_concentration (hb : B ⊆ V.powerset) (hu : UC B)
    (hs : 0 < ((pairRegion V B).card:ℝ))
    (hgap : 9 * (((lowSet V B 2).card:ℝ) *
        ((2:ℝ)^V.card - (lowSet V B 2).card - (pairRegion V B).card)) <
        2 * ((pairRegion V B).card:ℝ)^2) :
    ∃ A ⊆ V, A.card = 2 ∧ 2 * ((pairRegion V B).card:ℝ) <
      3 * ((pairGroup V B {A}).card:ℝ) := by
  let S := pairRegion V B
  have gap (K : Finset (Finset α)) := pair_gap hgap (pair_partition hb hu K)
  by_contra! h
  have small (K : Finset (Finset α)) (hk : K ⊆ S.image (moving V B)) :
      3 * ((pairGroup V B K).card:ℝ) < S.card := by
    induction K using Finset.induction_on with
    | empty => simpa [pairGroup,S] using hs
    | @insert A K _ ih =>
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (hk (mem_insert_self A K))
      have h₁ := (gap {moving V B y}).resolve_right
        (not_lt.mpr (h _ (moving_sub V B y) (mem_filter.mp hy).2))
      have h₂ := ih ((subset_insert _ K).trans hk)
      have h₃ : ((pairGroup V B (insert (moving V B y) K)).card:ℝ) ≤
          ((pairGroup V B {moving V B y}).card:ℝ) + (pairGroup V B K).card := by
        have hsub : pairGroup V B (insert (moving V B y) K) ⊆
            pairGroup V B {moving V B y} ∪ pairGroup V B K := by
          intro t ht
          obtain ⟨ht,he⟩ := mem_filter.mp ht
          exact mem_union.mpr ((mem_insert.mp he).imp
            (fun e => mem_filter.mpr ⟨ht,mem_singleton.mpr e⟩)
            (fun e => mem_filter.mpr ⟨ht,e⟩))
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      refine (gap _).resolve_right ?_
      linarith only [h₁,h₂,h₃]
  have hbad := small _ Subset.rfl
  have he : pairGroup V B (S.image (moving V B)) = S :=
    Subset.antisymm (filter_subset _ _) fun _ hy => mem_filter.mpr ⟨hy,mem_image_of_mem _ hy⟩
  rw [he] at hbad
  linarith only [hbad,hs]

end Trigger
