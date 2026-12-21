import Shape
import ShapeProfile
import Cuts

/-! # The near-equality case forces a large family of square fibres -/
namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] {V : Finset α} {B : Finset (Finset α)}

theorem slack_sum (hb : B ⊆ V.powerset) (hu : UC B) (ht : tiny V B) :
    twoLoss V.card (lowSet V B 2).card (lowSet V B 3).card ≤
      mass V B - 2 * (B.card:ℝ) + ∑ x ∈ B, extra (basin V B x) := by
  have h := two_levels hb hu ht
  rw [basin_split hb hu] at h
  refine h.trans_eq ?_
  have hc : 2 * (B.card:ℝ) = ∑ _x ∈ B, (2:ℝ) := by simp [mul_comm]
  rw [mass,hc,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  let D := basin V B x
  let m := (D.card:ℝ)
  have pos : 0 < m := basin_pos hb hx
  have eq : (∑ z ∈ D, 1 / ((basin V B (coreRow B (x ∪ z))).card:ℝ) *
      (2 * ((x ∪ z).card:ℝ) - (V.card:ℝ) - 2)) =
      (∑ z ∈ D, ((2 * (x.card:ℝ) - (V.card:ℝ) - 2) + 2 * (z.card:ℝ))) / m := by
    rw [sum_div]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨e,d⟩ := basin_eq hz
    rw [e,card_union_of_disjoint d,Nat.cast_add]
    change (1/m)*_ = _
    ring
  rw [eq,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,add_div]
  change m * _ / m + _ = _
  rw [mul_div_cancel_left₀ _ pos.ne']
  rfl

/-- The parameter r includes one slot for the possible empty row.
The constant term in the bound on the other layer covers that slot. -/
theorem square_lower (hb : B ⊆ V.powerset) (hu : UC B) (ht : tiny V B)
    (hn : 6 ≤ V.card) (r η : ℝ) (he : 0 ≤ η) (hr : (B.card:ℝ) ≤ r)
    (hd : (2:ℝ)^V.card / 5 ≤ r + B.card)
    (hm : mass V B + η + 2*r ≤ (2:ℝ)^V.card / 4) :
    (2:ℝ)^V.card / 6 + 9 * ((lowSet V B 2).card:ℝ) + 10*η ≤ (squareSet V B).card := by
  obtain ⟨c₁,c₂⟩ := shape_cost hb hu
  have low := slack_sum hb hu ht
  unfold twoLoss at low
  have a : ((squareSet V B).card:ℝ) + ((lowSet V B 3).card:ℝ) ≤ (Up V B).card :=
    by exact_mod_cast square_low_card V B
  unfold tiny at ht
  refine many_squares _ _ _ hn (low_order V B) ?_ _ _ he (by linarith only [ht,a]) ?_
  · linarith only [ht,a,Nat.cast_nonneg (α:=ℝ) (squareSet V B).card]
  · dsimp only
    exact ⟨by linarith only [low,c₁,hd,hm,ht], by linarith only [low,c₂,hd,hm,ht,hr,he]⟩

end
end Trigger
