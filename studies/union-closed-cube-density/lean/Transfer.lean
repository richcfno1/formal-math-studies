import Basin
import UpMass
import DownEdges

/-! # Transport each row uniformly to the sets with that largest row -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] {V : Finset α} {B : Finset (Finset α)}

theorem basin_split (hb : B ⊆ V.powerset) (hu : UC B) (f : Finset α → ℝ) :
    (∑ y ∈ Up V B, f y) = ∑ x ∈ B, ∑ z ∈ basin V B x, f (x ∪ z) := by
  rw [← sum_fiberwise_of_maps_to (fun _ h => core_mem hu h) f]
  exact sum_congr rfl fun x hx => basin_sum hb hx f

theorem basin_card (hb : B ⊆ V.powerset) (hu : UC B) :
    ((Up V B).card:ℝ) = ∑ x ∈ B, ((basin V B x).card:ℝ) := by
  simpa using basin_split hb hu (fun _ => 1)

theorem basin_pos (hb : B ⊆ V.powerset) {x : Finset α} (hx : x ∈ B) :
    0 < ((basin V B x).card:ℝ) := by
  exact_mod_cast card_pos.mpr (basin_data hb hx).1

/-- A linear cost for the mean number of extra elements in a fibre
gives a linear lower bound on the total signed size of the original rows. -/
theorem cost_transfer (hb : B ⊆ V.powerset) (ht : tiny V B) (hu : UC B) (p q : ℝ)
    (hcost : ∀ x ∈ B, let D := basin V B x
                      let m := (D.card:ℝ)
                      2 * (∑ z ∈ D, (z.card:ℝ)) ≤ (2 - p + q*m)*m) :
    p * B.card - q * (Up V B).card ≤ mass V B := by
  let f := fun s => 1 / ((basin V B (coreRow B s)).card:ℝ)
  have nn (s : Finset α) (_ : s ∈ Up V B) : 0 ≤ f s := by unfold f; positivity
  have mono (s : Finset α) (hs : s ∈ Up V B) (t : Finset α) (ht' : t ∈ Up V B)
      (hst : s ⊆ t) : f s ≤ f t := by
    apply div_le_div_of_nonneg_left zero_le_one (basin_pos hb (core_mem hu ht'))
    exact_mod_cast card_le_card (basin_mono hu hs hst)
  have h := small_up_mass ht f nn mono
  rw [basin_split hb hu] at h
  suffices le : 0 ≤ ∑ x ∈ B,
      (2 * (x.card:ℝ) - (V.card:ℝ) - p + q * ((basin V B x).card:ℝ)) by
    rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← basin_card hb hu] at le
    unfold mass
    linarith
  apply h.trans
  refine sum_le_sum fun x hx => ?_
  let D := basin V B x
  let m := (D.card:ℝ)
  have pos : 0 < m := basin_pos hb hx
  have eq : (∑ z ∈ D, f (x ∪ z) * (2 * ((x ∪ z).card:ℝ) - (V.card:ℝ) - 2)) =
      (∑ z ∈ D, ((2 * (x.card:ℝ) - (V.card:ℝ) - 2) + 2 * (z.card:ℝ))) / m := by
    rw [sum_div]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨e,d⟩ := basin_eq hz
    unfold f
    rw [e,card_union_of_disjoint d,Nat.cast_add]
    change (1/m)*_ = _
    ring
  rw [eq,div_le_iff₀ pos,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have k := hcost x hx
  dsimp only [m,D] at *
  linarith only [k]

theorem generator_bounds (hb : B ⊆ V.powerset) (ht : tiny V B) (hu : UC B) :
    3 * (B.card:ℝ) - (Up V B).card ≤ mass V B ∧
    2 * (B.card:ℝ) - (Up V B).card / 2 ≤ mass V B ∧
    (B.card:ℝ) - (Up V B).card / 4 ≤ mass V B := by
  have edges (x : Finset α) (hx : x ∈ B) :=
    down_edges V _ (basin_data hb hx).2.1 (basin_data hb hx).2.2
  have h₁ := cost_transfer hb ht hu 3 1 (by
    intro x hx
    dsimp only
    linarith only [(edges x hx).1])
  have h₂ := cost_transfer hb ht hu 2 (1/2) (by
    intro x hx
    dsimp only
    linarith only [(edges x hx).2.1])
  have h₃ := cost_transfer hb ht hu 1 (1/4) (by
    intro x hx
    dsimp only
    linarith only [(edges x hx).2.2])
  exact ⟨by linarith, by linarith, by linarith⟩

end
end Trigger
