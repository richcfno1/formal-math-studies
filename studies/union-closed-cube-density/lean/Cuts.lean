import LowSet

/-! # A lower bound on the slack at the second and third levels -/
namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] {V : Finset α} {B : Finset (Finset α)}

def remWeight (m : ℕ) : ℝ :=
  1 / ((max 4 m : ℕ):ℝ) + if m = 1 then 1/2 else 0

theorem rem_nonneg (m : ℕ) : 0 ≤ remWeight m := by
  unfold remWeight
  split <;> positivity

theorem rem_anti {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    remWeight b ≤ remWeight a := by
  apply add_le_add
  · apply div_le_div_of_nonneg_left zero_le_one
    · exact_mod_cast (show 0 < max 4 a by omega)
    · exact_mod_cast max_le_max (le_refl 4) hab
  · split_ifs <;> norm_num
    omega

theorem rem_split (m : ℕ) (hm : 0 < m) :
    1 / (m:ℝ) = remWeight m + (if m ≤ 2 then 1/6 else 0) + (if m ≤ 3 then 1/12 else 0) := by
  rcases le_or_gt 4 m with h|h
  · simp [remWeight,max_eq_right h,show m ≠ 1 by omega,show ¬m ≤ 2 by omega,show ¬m ≤ 3 by omega]
  · have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [remWeight]

theorem level_score (hu : UC B) (V : Finset α) (k : ℕ) :
    profile V.card (lowSet V B k).card - 2 * ((lowSet V B k).card:ℝ) ≤
      ∑ y ∈ lowSet V B k, (2*(y.card:ℝ)-(V.card:ℝ)-2) := by
  have sub : lowSet V B k ⊆ V.powerset :=
    (filter_subset _ (Up V B)).trans (filter_subset _ _)
  have a := cube_edge V _ sub (low_upper hu V k)
  unfold mass at a
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith

def twoLoss (n p q : ℕ) : ℝ :=
  (profile n p - 2 * (p:ℝ))/6 + (profile n q - 2 * (q:ℝ))/12

theorem two_levels (hb : B ⊆ V.powerset) (hu : UC B) (ht : tiny V B) :
    twoLoss V.card (lowSet V B 2).card (lowSet V B 3).card ≤
      ∑ y ∈ Up V B, (1 / ((basin V B (coreRow B y)).card:ℝ)) *
        (2 * (y.card:ℝ) - (V.card:ℝ) - 2) := by
  let m := fun y => (basin V B (coreRow B y)).card
  let f := fun y => remWeight (m y)
  let b := fun y : Finset α => 2 * (y.card:ℝ) - (V.card:ℝ) - 2
  have pos (s : Finset α) (hs : s ∈ Up V B) : 0 < m s :=
    card_pos.mpr (basin_data hb (core_mem hu hs)).1
  have hm (s : Finset α) (hs : s ∈ Up V B) (t : Finset α) (ht' : t ∈ Up V B)
      (hst : s ⊆ t) : f s ≤ f t :=
    rem_anti (pos _ ht') (card_le_card (basin_mono hu hs hst))
  have r := small_up_mass ht f (fun _ _ => rem_nonneg _) hm
  have he : (∑ y ∈ Up V B, (1 / (m y:ℝ)) * b y) =
      (∑ y ∈ Up V B, f y * b y) +
        (∑ y ∈ lowSet V B 2, b y)/6 + (∑ y ∈ lowSet V B 3, b y)/12 := by
    unfold lowSet
    rw [sum_filter,sum_filter,sum_div,sum_div,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [rem_split _ (pos _ hy)]
    unfold f m
    split_ifs <;> ring
  change _ ≤ ∑ y ∈ Up V B, (1 / (m y:ℝ)) * b y
  rw [he]
  unfold twoLoss b
  linarith only [r,level_score hu V 2,level_score hu V 3]

end
end Trigger
