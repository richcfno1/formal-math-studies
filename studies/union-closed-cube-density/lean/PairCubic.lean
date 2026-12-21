import PairEvents

/-! # The cubic necessary condition for the two-point region -/

namespace Trigger

open Finset

variable {α : Type} [LinearOrder α] {V : Finset α} {B R : Finset (Finset α)}

/-- A fixed two-point support permits at most four residues per core,
and its cores avoid each coordinate in the pair. -/
theorem pair_missing (hb : B ⊆ V.powerset) (hu : UC B) {A : Finset α}
    (ha : A.card = 2) {i : α} (hi : i ∈ A) :
    ((pairGroup V B {A}).card:ℝ) ≤ 4 * (B.card - col B i) := by
  let T := pairGroup V B {A}
  let H := B.filter fun x => i ∉ x
  let f := fun y => (coreRow B y,y \ coreRow B y)
  have hsub : T.image f ⊆ H ×ˢ A.powerset := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨hy,hk⟩ := mem_filter.mp hy
    have he := mem_singleton.mp hk
    have hy' := (mem_filter.mp hy).1
    have hm : i ∈ moving V B y := by rwa [he]
    have hn := disjoint_right.mp (basin_eq (moving_singleton hb hu hy' hm)).2
      (mem_singleton_self _)
    refine mem_product.mpr ⟨mem_filter.mpr ⟨core_mem hu hy',hn⟩,mem_powerset.mpr ?_⟩
    rw [← he]
    exact fun _ hk => mem_biUnion.mpr ⟨_,residue_mem hy',hk⟩
  have hinj : Function.Injective f :=
    Function.LeftInverse.injective (g := fun t : Finset α × Finset α => t.1 ∪ t.2)
      (fun y => union_sdiff_of_subset (core_sub B y))
  have hcount := card_le_card hsub
  rw [card_image_of_injective _ hinj,card_product,card_powerset,ha] at hcount
  have hl : (T.card:ℝ) ≤ (H.card:ℝ) * 2^2 := by exact_mod_cast hcount
  have he : col B i + (H.card:ℝ) = B.card := by
    unfold col H
    exact_mod_cast card_filter_add_card_filter_not (s := B) (fun x => i ∈ x)
  change (T.card:ℝ) ≤ _
  linarith only [he,hl]

/-- Transfer the gap test and the large-root bound from a lower estimate S
to the actual mass s. The formulation allows a rational underestimate A. -/
theorem pair_root {S s p N A η : ℝ} (hp : 0 ≤ p) (hs : 0 < S) (he : 0 ≤ η)
    (hl : S + 8 * η ≤ s) (hg : 9 * (p * (N - p - S)) < 2 * S^2)
    (hr : p * (N - p - S) ≤ A * (S - A)) :
    9 * (p * (N - p - s)) < 2 * s^2 ∧
    ∀ a : ℝ, 2 * s < 3 * a → a * (s - a) ≤ p * (N - p - s) → A + 4 * η ≤ a := by
  have hle : S ≤ s := by linarith only [hl,he]
  have hsq := pow_le_pow_left₀ hs.le hle 2
  have hm := mul_le_mul_of_nonneg_left (show N - p - s ≤ N - p - S by
    linarith only [hle]) hp
  refine ⟨by linarith only [hsq,hg,hm],?_⟩
  intro a ha hc
  by_contra! h
  have e := mul_pos (show 0 < (2*A-S) - (2*a-s) by linarith only [h,hl])
    (show 0 < (2*A-S) + (2*a-s) by linarith only [h,hl,ha,hle,hs])
  linarith only [hsq,hm,hr,hc,e]

/-- In count units the right side is four times the size of the first
level times the square of the cube size. Divide by the cube size cubed
to obtain the probability version. -/
theorem pair_cubic (hb : B ⊆ V.powerset) (hu : UC B) (hr : R ⊆ V.powerset)
    (hst : ∀ x ∈ R, ∀ y ∈ B, x ∪ y ∈ B) (hle : B.card ≤ R.card)
    {S A η : ℝ} (he : 0 ≤ η) (hs : 0 < S) (ha : 0 ≤ A)
    (hc : ∀ i ∈ V, (R.card:ℝ) + B.card - η ≤ 2 * (col R i + col B i))
    (hl : S + 8 * η ≤ (pairRegion V B).card)
    (hg : 9 * (((lowSet V B 2).card:ℝ) *
      ((2:ℝ)^V.card - (lowSet V B 2).card - S)) < 2 * S^2)
    (hroot : ((lowSet V B 2).card:ℝ) * ((2:ℝ)^V.card - (lowSet V B 2).card - S)
      ≤ A * (S - A)) :
    A^3 ≤ 4 * ((2:ℝ)^V.card)^2 * (lowSet V B 1).card := by
  obtain ⟨hgap,hbig⟩ := pair_root (Nat.cast_nonneg _) hs he hl hg hroot
  obtain ⟨T,ht,htc,hlarge⟩ := pair_concentration hb hu (by linarith only [hl,he,hs]) hgap
  have hmass := hbig _ hlarge (pair_partition hb hu {T})
  have hle' : (B.card:ℝ) ≤ R.card := by exact_mod_cast hle
  have hcol (k : α) (hk : k ∈ T) : A/2 ≤ 2 * col R k := by
    have hm := pair_missing hb hu htc hk
    linarith only [hc k (ht hk),hm,hmass,hle',he]
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp htc
  have hsub : pairGroup V B {{i,j}} ⊆ inside V B {i,j} := by
    intro y hy
    obtain ⟨hy,hk⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_singleton.mp hk).subset⟩
  have hcount : ((pairGroup V B {{i,j}}).card:ℝ) ≤ (inside V B {i,j}).card :=
    by exact_mod_cast card_le_card hsub
  have h₀ : A ≤ ((inside V B {i,j}).card:ℝ) := by linarith only [hmass,hcount,he]
  have h₁ := mul_le_mul h₀ (hcol i (mem_insert_self _ _)) (by positivity) (by positivity)
  have h₂ := mul_le_mul h₁ (hcol j (by simp)) (by positivity) (h₁.trans' (by positivity))
  have h₃ := h₂.trans (pair_triple hb hu hr hst i j)
  linarith only [h₃]

end Trigger
