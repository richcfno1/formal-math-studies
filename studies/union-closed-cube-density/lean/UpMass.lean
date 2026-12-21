import EdgeIso
import Profile
import Layer

/-! # Increasing weights on a small upper family -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] {V : Finset α} {B : Finset (Finset α)}

theorem small_up_mass (ht : tiny V B) (f : Finset α → ℝ)
    (hn : ∀ s ∈ Up V B, 0 ≤ f s)
    (hm : ∀ s ∈ Up V B, ∀ t ∈ Up V B, s ⊆ t → f s ≤ f t) :
    0 ≤ ∑ s ∈ Up V B, f s * (2 * (s.card:ℝ) - (V.card:ℝ) - 2) := by
  let g := fun s => if s ∈ Up V B then f s else 0
  let b := fun s : Finset α => 2 * (s.card:ℝ) - (V.card:ℝ) - 2
  have sub : Up V B ⊆ V.powerset := filter_subset _ _
  have hh (s : Finset α) (hs : s ∈ Up V B) : f s = g s := (ite_eq_left hs).symm
  have ff (s : Finset α) (_ : s ∈ V.powerset) (hs : s ∉ Up V B) : g s = 0 := ite_eq_right hs
  have hnn (s : Finset α) (hs : s ∈ V.powerset) : 0 ≤ g s := by
    by_cases h : s ∈ Up V B
    · exact (hn s h).trans_eq (hh s h)
    · exact (ff s hs h).symm.le
  have mono (s : Finset α) (hs : s ∈ V.powerset) (t : Finset α)
      (ht' : t ∈ V.powerset) (hst : s ⊆ t) : g s ≤ g t := by
    by_cases h : s ∈ Up V B
    · obtain ⟨x,hx,hxs⟩ := (mem_filter.mp h).2
      have h' : t ∈ Up V B := mem_filter.mpr ⟨ht',x,hx,hxs.trans hst⟩
      rw [← hh _ h, ← hh _ h']
      exact hm s h t h' hst
    · rw [ff s hs h]
      exact hnn t ht'
  have aux (A : Finset (Finset α)) (ha : A ⊆ Up V B) (hu : upperOn V A) :
      0 ≤ ∑ s ∈ A, b s := by
    have ca : (A.card:ℝ) ≤ (Up V B).card := by exact_mod_cast card_le_card ha
    unfold tiny at ht
    have le := (third_profile V.card A.card (by linarith [Nat.cast_nonneg (α:=ℝ) A.card])).2.1
      (by linarith)
    have low := le.trans (cube_edge V A (ha.trans sub) hu)
    unfold mass at low
    unfold b
    rw [sum_sub_distrib, sum_const,nsmul_eq_mul]
    linarith
  have h := layer_bound V (Up V B) g b hnn ff mono aux
  rw [← sum_subset sub (fun s hs h' => by rw [ff s hs h',zero_mul])] at h
  exact h.trans_eq (sum_congr rfl fun s hs => by rw [← hh s hs])

theorem up_gap (ht : tiny V B) :
    3 * ((Up V B).card:ℝ) + 1 ≤ (2:ℝ)^V.card := by
  unfold tiny at ht
  have e : 3 * (Up V B).card < 2 ^ V.card := by exact_mod_cast ht
  exact_mod_cast Nat.succ_le_of_lt e

end
end Trigger
