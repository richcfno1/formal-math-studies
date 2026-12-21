import SquareCut
import Threshold
import Slack
import ColumnBudget
import PairCubic

/-! # Ruling out density one tenth -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] [Fintype α] {F : Finset (Finset α)}

theorem scarce_tenth (hu : UC F) (hr : Scarce F) (hx : ∃ x ∈ F, x.Nonempty) :
    120 * F.card + 40 * Fintype.card α < 12 * 2 ^ Fintype.card α + 145 := by
  by_contra! h
  obtain ⟨hc,ht,he⟩ := clean_family hu (thin_of_scarce hu hr)
  let G := F.erase ∅
  let V := (univ : Finset α)
  have hv : 7 ≤ V.card := at_least_seven hu hr hx
  obtain ⟨j,hj,hl⟩ := ht V (card_pos.mp (by omega))
  let W := V.erase j
  let R := under W G
  let B := link (under V G) j
  let η := -(mass V G - (2 * col G j - (G.card : ℝ)))
  let r := (R.card:ℝ) + (8*(W.card:ℝ) + 3)/24
  have a : W.card + 1 = V.card := card_erase_add_one hj
  have hn : 6 ≤ W.card := by omega
  have eq : under V G = G := filter_eq_self.mpr fun _ _ => subset_univ _
  obtain ⟨hb,hb',sz,sm,sg⟩ := slice_data hc hj
  have dec : (G.card:ℝ) = (R.card:ℝ) + B.card := by
    exact_mod_cast (show G.card = R.card + B.card from (congrArg card eq.symm).trans sz)
  have bj : col G j = (B.card:ℝ) := by
    unfold col
    rw [← eq]
    exact_mod_cast sg.symm
  have hs : ∀ i, 2 * col G i - (G.card : ℝ) ≤ 0 := scarce_column hr
  have br : (B.card:ℝ) ≤ R.card := by linarith only [dec,bj,hs j]
  have re : R ⊆ W.powerset := fun s h => mem_powerset.mpr (mem_filter.mp h).2
  have pos : (F.card:ℝ) ≤ (G.card:ℝ) + 1 := by
    exact_mod_cast (show F.card ≤ G.card + 1 by
      unfold G
      by_cases hem : ∅ ∈ F
      · exact (card_erase_add_one hem).symm.le
      · rw [erase_eq_of_notMem hem]
        omega)
  have e : 0 ≤ η := neg_nonneg.mpr ((total_scarce hr).2 j)
  have rb : (B.card:ℝ) ≤ r := by
    unfold r
    linarith only [br,Nat.cast_nonneg (α:=ℝ) W.card]
  have d : (2:ℝ)^W.card / 5 ≤ r + B.card := by
    have hh : 12 * (2:ℝ)^V.card + 145 ≤ 120 * (F.card:ℝ) + 40 * (V.card:ℝ) := by
      unfold V
      rw [card_univ]
      exact_mod_cast h
    rw [← a,pow_succ,Nat.cast_add,Nat.cast_one] at hh
    unfold r
    linarith only [hh,dec,pos]
  have left : mass V G = mass W R + mass W B + (B.card:ℝ) - (R.card:ℝ) :=
    (congrArg (mass V) eq.symm).trans sm
  have t : mass W B + η + 2*r ≤ (2:ℝ)^W.card / 4 := by
    have tail := tail_two hc ht he W (by omega)
    change 2*(R.card:ℝ) - 1/4 * (2:ℝ)^W.card + (8*(W.card:ℝ)+3)/12 ≤ mass W R at tail
    unfold η r
    linarith only [tail,dec,left,bj]
  have huge := square_lower hb hb' hl hn r η e rb d t
  exact square_contradiction hb hb' re (cross_union hc hj) (by exact_mod_cast br)
    η e (column_budget hs j) huge

/-- At least one member must be nonempty. A point at frequency exactly
one half meets the conclusion. -/
theorem frankl_tenth (hu : UC F) (hx : ∃ x ∈ F, x.Nonempty)
    (hd : 2 ^ Fintype.card α ≤ 10 * F.card) :
    ∃ i : α, F.card ≤ 2 * (F.filter fun s => i ∈ s).card := by
  by_contra! hr
  have h := scarce_tenth hu hr hx
  have h₇ := at_least_seven hu hr hx
  rw [card_univ] at h₇
  omega

end
end Trigger
