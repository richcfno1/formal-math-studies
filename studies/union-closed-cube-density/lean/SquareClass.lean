import SquareHarris
import LowSet

/-! # A free coordinate common to most square fibres -/

namespace Trigger
open Finset
variable {α : Type} [LinearOrder α] {V : Finset α} {B E : Finset (Finset α)}

/-- Group all squares whose free pair meets J. Different pairs may
belong to the same group, which suffices to select a single coordinate. -/
def squareGroup (V : Finset α) (B : Finset (Finset α)) (J : Finset α) :
    Finset (Finset α) :=
  (squareSet V B).filter fun y => ∃ i ∈ J, {i} ∈ basin V B (coreRow B y)

def squareCover (V : Finset α) (B E : Finset (Finset α)) : Finset (Finset α) :=
  Up V E ∪ lowSet V B 2

theorem square_cover_data (hu : UC B) (he : E ⊆ squareSet V B) :
    squareCover V B E ⊆ V.powerset ∧ upperOn V (squareCover V B E) ∧
    (E.card:ℝ) + (lowSet V B 2).card ≤ (squareCover V B E).card := by
  have hsub : E ⊆ V.powerset := he.trans ((filter_subset _ _).trans (filter_subset _ _))
  have hd : Disjoint E (lowSet V B 2) := by
    refine disjoint_left.mpr fun y hy hl => ?_
    obtain ⟨A,_,hc,ha⟩ := (mem_filter.mp (he hy)).2
    have ht := (mem_filter.mp hl).2
    rw [ha,card_powerset,hc] at ht
    contradiction
  refine ⟨union_subset (filter_subset _ _) ((filter_subset _ _).trans (filter_subset _ _)),?_,?_⟩
  · intro s hs t ht hst
    exact mem_union.mpr ((mem_union.mp hs).imp (fun h => up_upper V E _ h _ ht hst)
      (fun h => low_upper hu V 2 _ h _ ht hst))
  · have h : E ⊆ Up V E := fun y hy => mem_filter.mpr ⟨hsub hy,y,hy,Subset.rfl⟩
    have hh := card_le_card (union_subset_union h (Subset.rfl : lowSet V B 2 ⊆ lowSet V B 2))
    rw [card_union_of_disjoint hd] at hh
    exact_mod_cast hh

/-- When a square loses one of its two free coordinates, at most two
members of its basin survive. -/
theorem square_lost (hb : B ⊆ V.powerset) (hu : UC B) {y t : Finset α} {i : α}
    (hy : y ∈ squareSet V B) (hi : {i} ∈ basin V B (coreRow B y))
    (ht : t ∈ V.powerset) (hyt : y ⊆ t) (hn : {i} ∉ basin V B (coreRow B t)) :
    t ∈ lowSet V B 2 := by
  obtain ⟨hy',A,_,hc,ha⟩ := mem_filter.mp hy
  have ht' := up_upper V B _ hy' _ ht hyt
  rw [ha,mem_powerset,singleton_subset_iff] at hi
  have hsub : basin V B (coreRow B t) ⊆ (A.erase i).powerset := by
    intro z hz
    have hz' := basin_mono hu hy' hyt hz
    rw [ha,mem_powerset] at hz'
    exact mem_powerset.mpr (subset_erase.mpr ⟨hz',fun e =>
      hn ((basin_data hb (core_mem hu ht')).2.2 z hz _ (singleton_subset_iff.mpr e))⟩)
  refine mem_filter.mpr ⟨ht', (card_le_card hsub).trans ?_⟩
  rw [card_powerset,card_erase_of_mem hi,hc]
  decide

theorem square_partition (hb : B ⊆ V.powerset) (hu : UC B) (J : Finset α) :
    let S := squareSet V B
    let L := lowSet V B 2
    let G := squareGroup V B J
    ((G.card:ℝ) + L.card) * (((S \ G).card:ℝ) + L.card) ≤ (2:ℝ)^V.card * L.card := by
  let S := squareSet V B
  let L := lowSet V B 2
  let G := squareGroup V B J
  let U := squareCover V B G
  let W := squareCover V B (S \ G)
  obtain ⟨hsu,huu,hu'⟩ := square_cover_data hu (show G ⊆ S from filter_subset _ _)
  obtain ⟨hsw,huw,hw'⟩ := square_cover_data hu (show S \ G ⊆ S from sdiff_subset)
  have hsub : U ∩ W ⊆ L := by
    intro t ht
    obtain ⟨ht₁,ht₂⟩ := mem_inter.mp ht
    rcases mem_union.mp ht₁ with h₁ | h₁
    · rcases mem_union.mp ht₂ with h₂ | h₂
      · obtain ⟨htV,y,hy,hyt⟩ := mem_filter.mp h₁
        obtain ⟨_,z,hz,hzt⟩ := mem_filter.mp h₂
        obtain ⟨hs,i,hij,hi⟩ := mem_filter.mp hy
        obtain ⟨hz',hz''⟩ := mem_sdiff.mp hz
        refine square_lost hb hu hs hi htV hyt fun h => hz'' ?_
        exact mem_filter.mpr ⟨hz',i,hij,basin_mono hu (mem_filter.mp hz').1 hzt h⟩
      · exact h₂
    · exact h₁
  have he : ((U ∩ W).card:ℝ) ≤ L.card := by exact_mod_cast card_le_card hsub
  exact (mul_le_mul hu' hw' (by positivity) (by positivity)).trans
    ((harris_cube hsu hsw huu huw).trans (mul_le_mul_of_nonneg_left he (by positivity)))

/-- The product bound prevents any such partition from being balanced. -/
theorem square_gap {N p a b : ℝ} (hn : 0 < N) (hp : 0 ≤ p)
    (hs : N/6 + 9*p ≤ a+b) (hm : (a+p)*(b+p) ≤ N*p) :
    a < N/18 ∨ b < N/18 := by
  by_contra! hg
  have h₁ := mul_nonneg (sub_nonneg.mpr hg.1) (sub_nonneg.mpr hg.2)
  have h₂ := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ p+N/18 by positivity)
  linarith only [hm,h₁,h₂,sq_nonneg (10*p-N/6),sq_pos_of_pos hn]

theorem square_dichotomy (hb : B ⊆ V.powerset) (hu : UC B)
    (hs : (2:ℝ)^V.card / 6 + 9 * ((lowSet V B 2).card:ℝ) ≤ (squareSet V B).card)
    (J : Finset α) :
    ((squareGroup V B J).card:ℝ) < (2:ℝ)^V.card / 18 ∨
      ((squareSet V B).card:ℝ) - (2:ℝ)^V.card / 18 < (squareGroup V B J).card := by
  let G := squareGroup V B J
  have hsub : G ⊆ squareSet V B := filter_subset _ _
  have he : (((squareSet V B \ G).card:ℝ) + G.card) = (squareSet V B).card :=
    by exact_mod_cast card_sdiff_add_card_eq_card hsub
  have hs' : (2:ℝ)^V.card / 6 + 9 * ((lowSet V B 2).card:ℝ) ≤
      (G.card:ℝ) + (squareSet V B \ G).card := by linarith only [he,hs]
  rcases square_gap (by positivity) (by positivity) hs' (square_partition hb hu J) with h|h
  · exact .inl h
  · right
    change _ < (G.card:ℝ)
    linarith only [he,h]

theorem square_all (V : Finset α) (B : Finset (Finset α)) :
    squareGroup V B V = squareSet V B := by
  refine Subset.antisymm (filter_subset _ _) fun y hy => mem_filter.mpr ⟨hy,?_⟩
  obtain ⟨A,hav,hc,ha⟩ := (mem_filter.mp hy).2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by rw [hc]; decide)
  exact ⟨i,mem_powerset.mp hav hi,by rwa [ha,mem_powerset,singleton_subset_iff]⟩

theorem square_insert (V : Finset α) (B : Finset (Finset α)) (J : Finset α) (i : α) :
    ((squareGroup V B (insert i J)).card:ℝ) ≤
      ((squareGroup V B {i}).card:ℝ) + (squareGroup V B J).card := by
  have hsub : squareGroup V B (insert i J) ⊆ squareGroup V B {i} ∪ squareGroup V B J := by
    intro y hy
    obtain ⟨hs,k,hk,h⟩ := mem_filter.mp hy
    rcases mem_insert.mp hk with rfl|hk
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,k,mem_singleton_self _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,k,hk,h⟩)
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

/-- If no individual coordinate is heavy, adjoining one coordinate at a
time keeps the group below the gap. The full group cannot be this small. -/
theorem square_common (hb : B ⊆ V.powerset) (hu : UC B)
    (hs : (2:ℝ)^V.card / 6 + 9 * ((lowSet V B 2).card:ℝ) ≤ (squareSet V B).card) :
    ∃ i ∈ V, ((squareSet V B).card:ℝ) - (2:ℝ)^V.card / 18 <
      (squareGroup V B {i}).card := by
  by_contra! hh
  have hn : 0 < (2:ℝ)^V.card := by positivity
  have hp : 0 ≤ ((lowSet V B 2).card:ℝ) := Nat.cast_nonneg _
  have small (J : Finset α) (hJ : J ⊆ V) :
      ((squareGroup V B J).card:ℝ) < (2:ℝ)^V.card / 18 := by
    induction J using Finset.induction_on with
    | empty =>
      have hz : squareGroup V B ∅ = ∅ := by simp [squareGroup]
      rw [hz,card_empty,Nat.cast_zero]
      positivity
    | @insert i J _ ih =>
      have h₁ := (square_dichotomy hb hu hs {i}).resolve_right
        (not_lt.mpr (hh i (hJ (mem_insert_self _ _))))
      have h₂ := ih ((subset_insert i J).trans hJ)
      refine (square_dichotomy hb hu hs (insert i J)).resolve_right ?_
      linarith only [hs,hp,h₁,h₂,square_insert V B J i]
  have he := small V Subset.rfl
  rw [square_all] at he
  linarith only [he,hs,hp,hn]

end Trigger
