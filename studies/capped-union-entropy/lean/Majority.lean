import Project
import Separate

/-!
# Strict majority after projecting to the active data bits

A point with mask U occurs in all s primary layers outside U. Its own
primary layer supplies at least half a layer more. The extra rows from
unions of two or more layers number strictly less than one layer.
-/

namespace Capped.Symmetric
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] (s : ℕ)

theorem extra_card_lt (h : Fintype.card J = 2*s) (hs : 2 ≤ s) :
    (extra J s).card < 2^width s := by
  apply lt_of_le_of_lt (card_biUnion_le_card_mul _ _ (2^(width s - reps s))
    (fun t ht => layer_size_gap s h hs t (mem_filter.mp ht).2))
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_filter_le _ _))
  rw [card_univ,Fintype.card_finset,h,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have h₁ : 2*s < reps s := by unfold reps; nlinarith
  have h₂ : reps s ≤ width s := width_lower s
  omega

theorem reduced_size_lt (h : Fintype.card J = 2*s) (hs : 2 ≤ s) :
    (reduced J s (reps s)).card < (2*s+1) * 2^width s := by
  have hc : layers J s (reps s) ⊆ univ.biUnion (primary s) ∪ extra J s := by
    intro x hx
    rcases layers_split s hx with ⟨j,hj⟩ | he
    · exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
    · exact mem_union_right _ he
  have hp := card_biUnion_le_card_mul univ (primary s) _ (fun j _ => (primary_card s h j).le)
  rw [card_univ,h] at hp
  rw [reduced,Nat.succ_mul]
  exact lt_of_le_of_lt (card_image_le.trans ((card_le_card hc).trans (card_union_le _ _)))
    (Nat.add_lt_add_of_le_of_lt hp (extra_card_lt s h hs))

/-- At the point's own label, the projected layer permits setting its bit. -/
theorem insert_point (p : Point J s (reps s)) {x : Finset (Point J s (reps s))}
    (hx : x ∈ (primary s p.val.1.1).image (project s (reps s))) :
    insert p x ∈ (primary s p.val.1.1).image (project s (reps s)) := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have hb : Sum.inr p.val ∈ bits s (reps s) {p.val.1.1} := by
    exact (data_bits _ _ _ _ _ _).mpr
      ⟨mem_singleton_self _,p.property.1,singleton_subset_iff.mpr p.property.2⟩
  obtain ⟨hf,hu⟩ := (mem_layer _ _).mp hy
  refine mem_image.mpr ⟨insert (Sum.inr p.val) y,(mem_layer _ _).mpr
    ⟨hf.trans (subset_insert _ _),insert_subset (mem_union_right _ hb) hu⟩,?_⟩
  ext q
  simp [Subtype.ext_iff]

theorem half_projected_layer (p : Point J s (reps s)) :
    let A := (primary s p.val.1.1).image (project s (reps s))
    A.card ≤ 2 * (A.filter fun x => p ∈ x).card := by
  intro A
  have h : (A.filter fun x => p ∉ x).card ≤ (A.filter fun x => p ∈ x).card := by
    apply card_le_card_of_injOn (fun x => insert p x)
    · intro x hx
      exact mem_filter.mpr ⟨insert_point s p (mem_filter.mp hx).1,mem_insert_self _ _⟩
    · intro x hx y hy hxy
      have he := congrArg (fun z : Finset (Point J s (reps s)) => z.erase p) hxy
      simpa only [erase_insert (mem_filter.mp hx).2,erase_insert (mem_filter.mp hy).2] using he
  have hsplit := card_filter_add_card_filter_not (s := A) (fun x => p ∈ x)
  omega

theorem majority (h : Fintype.card J = 2*s) (hs : 2 ≤ s) (p : Point J s (reps s)) :
    1/2 < frequency (reduced J s (reps s)) p := by
  let A (j : J) := (primary s j).image (project s (reps s))
  let i := p.val.1.1
  let P := p.val.1.2ᶜ
  let B := (A i).filter fun x => p ∈ x
  have hc (j : J) : (A j).card = 2^width s := proj_card s h j
  have hb : 2^width s ≤ 2 * B.card := (hc i).symm.le.trans (half_projected_layer s p)
  have hp : P.card = s := by
    unfold P
    rw [card_compl,h,p.property.1]
    omega
  have hd : (↑P : Set J).PairwiseDisjoint A :=
    fun j _ l _ hj => proj_disjoint s h hs j l hj
  have hf : (P.biUnion A).card = s * 2^width s := by
    simp only [card_biUnion hd,hc,sum_const,hp,smul_eq_mul]
  have hdis : Disjoint (P.biUnion A) B := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    have hne : j ≠ i := fun he => mem_compl.mp hj (he.symm ▸ p.property.2)
    exact disjoint_left.mp (proj_disjoint s h hs j i hne) hx (mem_filter.mp hy).1
  have ha (j : J) : A j ⊆ reduced J s (reps s) :=
    image_mono _ (primary_sub s j)
  have hsub : P.biUnion A ∪ B ⊆ (reduced J s (reps s)).filter fun x => p ∈ x := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
      refine mem_filter.mpr ⟨ha j hx,?_⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      refine (mem_project _ _ _ _).mpr (((mem_layer _ _).mp hy).1 ?_)
      exact (data_forced _ _ _ _ _ _).mpr
        ⟨p.property.1, fun ht => mem_compl.mp hj (singleton_subset_iff.mp ht)⟩
    · exact mem_filter.mpr ⟨ha i (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have hdeg := card_le_card hsub
  rw [card_union_of_disjoint hdis,hf] at hdeg
  have hlt : (reduced J s (reps s)).card <
      2 * ((reduced J s (reps s)).filter fun x => p ∈ x).card := by
    apply lt_of_lt_of_le (reduced_size_lt s h hs)
    linarith only [hdeg,hb]
  have hpos : 0 < (reduced J s (reps s)).card :=
    lt_of_lt_of_le (by rw [hc]; positivity : 0 < (A i).card) (card_le_card (ha i))
  rw [frequency,div_lt_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hpos), one_mul, mul_comm _ (2 : ℝ)]
  exact_mod_cast hlt

end Capped.Symmetric
