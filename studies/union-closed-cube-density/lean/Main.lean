import First
import Force

/-! # A density bound for union-closed families -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] [Fintype α] {F : Finset (Finset α)}

theorem thin_of_scarce (hu : UC F) (hr : Scarce F) : Thin F :=
  peel_point (fun V A ha hu h => (root_profile _ _ h).trans (cube_edge V A ha hu)) hu hr

theorem at_least_seven (hu : UC F) (hr : Scarce F) (hx : ∃ x ∈ F, x.Nonempty) :
    7 ≤ (univ : Finset α).card := by
  obtain ⟨hc,ht,he⟩ := clean_family hu (thin_of_scarce hu hr)
  let G := F.erase ∅
  let V := (univ : Finset α)
  have h3 (s : Finset α) (hs : s ∈ G) : 3 ≤ s.card := by
    by_contra! h
    have hm : s ∈ under s G := mem_filter.mpr ⟨hs,Subset.rfl⟩
    rw [block_empty hc ht he (by omega)] at hm
    exact notMem_empty _ hm
  by_contra! h
  have hv : V.card ≤ 6 := by unfold V; omega
  have hz (s : Finset α) (hs : s ∈ G) : s.card = 3 := by
    have hmin := h3 s hs
    by_contra hne
    have hpos : 0 < mass V G := by
      unfold mass
      apply sum_pos'
      · intro t ht'
        have h₀ : (V.card:ℝ) ≤ 2*(t.card:ℝ) := by
          exact_mod_cast (show V.card ≤ 2*t.card by have := h3 t ht'; omega)
        linarith
      · refine ⟨s,hs,sub_pos.mpr ?_⟩
        exact_mod_cast (show V.card < 2*s.card by omega)
    exact hpos.not_ge (total_scarce hr).1
  obtain ⟨x,hxf,i,hi⟩ := hx
  have hxg : x ∈ G := mem_erase.mpr ⟨ne_empty_of_mem hi,hxf⟩
  have allmem (y : Finset α) (hy : y ∈ G) : i ∈ y := by
    have eq : y = x ∪ y := eq_of_subset_of_card_le subset_union_right
      (le_of_eq ((hz _ (hc _ hxg _ hy)).trans (hz y hy).symm))
    rw [eq]
    exact mem_union_left _ hi
  have ha := scarce_column hr i
  have eq : G.filter (fun t => i ∈ t) = G := filter_eq_self.mpr allmem
  change 2 * ((G.filter fun t => i ∈ t).card:ℝ) - G.card ≤ 0 at ha
  rw [eq] at ha
  have hp : (0:ℝ) < G.card := by exact_mod_cast card_pos.mpr ⟨x,hxg⟩
  linarith

/-- Deleting the empty row makes each individual column contribution
nonpositive. Omit the first peeled column from the sum. -/
theorem scarce_density (hu : UC F) (hr : Scarce F) (hx : ∃ x ∈ F, x.Nonempty) :
    672 * F.card + 128 * Fintype.card α ≤ 77 * 2 ^ Fintype.card α + 160 := by
  obtain ⟨hc,ht,he⟩ := clean_family hu (thin_of_scarce hu hr)
  let G := F.erase ∅
  let V := (univ : Finset α)
  have hv : 7 ≤ V.card := at_least_seven hu hr hx
  obtain ⟨j,hj,hl⟩ := ht V (card_pos.mp (by omega))
  have hv' : (V.erase j).card + 1 = V.card := card_erase_add_one hj
  have tail := tail4 hc ht he (V.erase j) (by omega)
  have eq : under V G = G := filter_eq_self.mpr fun _ _ => subset_univ _
  obtain ⟨hb,hb',sz,sm,sg⟩ := slice_data hc hj
  have strongtail := tail7 hc ht he (V.erase j) (by omega)
  have first := first_layer (by omega) hb hl hb'
  have hs := (total_scarce hr).2 j
  have c₁ : ((under V G).card:ℝ) =
      ((under (V.erase j) G).card:ℝ) + ((link (under V G) j).card:ℝ) := by
    exact_mod_cast sz
  have c₂ : ((link (under V G) j).card:ℝ) =
      (((under V G).filter fun s => j ∈ s).card:ℝ) := by exact_mod_cast sg
  have pos : (F.card:ℝ) ≤ ((under V G).card:ℝ) + 1 := by
    rw [eq]
    exact_mod_cast (show F.card ≤ G.card + 1 by
      unfold G
      by_cases hem : ∅ ∈ F
      · exact (card_erase_add_one hem).symm.le
      · rw [erase_eq_of_notMem hem]
        omega)
  change mass V G - (2 * (((G.filter fun s => j ∈ s).card:ℝ)) - (G.card:ℝ)) ≤ 0 at hs
  rw [← eq] at hs
  have hrare := scarce_column hr j
  change 2 * (((G.filter fun t => j ∈ t).card:ℝ)) - (G.card:ℝ) ≤ 0 at hrare
  rw [← eq] at hrare
  have n : 672 * (F.card:ℝ) + 128 * (V.card:ℝ) ≤ 77 * (2:ℝ)^V.card + 160 := by
    rw [← hv',pow_succ,Nat.cast_add,Nat.cast_one]
    rcases first with f|f
    · linarith only [strongtail,f,c₁,c₂,sm,pos,hs]
    · linarith only [tail,f,c₁,c₂,sm,pos,hs,hrare,Nat.cast_nonneg (α := ℝ) (V.erase j).card]
  unfold V at n
  rw [card_univ] at n
  exact_mod_cast n

/-- A nontrivial union-closed family of density at least 11/96
has a point in at least half of its rows. -/
theorem frankl_density (hu : UC F) (hx : ∃ x ∈ F, x.Nonempty)
    (hd : 11 * 2 ^ Fintype.card α ≤ 96 * F.card) :
    ∃ i : α, F.card ≤ 2 * (F.filter fun s => i ∈ s).card := by
  by_contra! hr
  have h := scarce_density hu hr hx
  have h₇ := at_least_seven hu hr hx
  rw [card_univ] at h₇
  omega

/-- A two-row family can have exact half-frequency at every point. -/
theorem pair_check :
    let G : Finset (Finset (Fin 2)) := {∅,univ}
    UC G ∧ (∃ x ∈ G, x.Nonempty) ∧ 11 * 2 ^ Fintype.card (Fin 2) ≤ 96 * G.card ∧
      ∀ i, G.card = 2 * (G.filter fun s => i ∈ s).card := by
  unfold UC
  decide

end
end Trigger
