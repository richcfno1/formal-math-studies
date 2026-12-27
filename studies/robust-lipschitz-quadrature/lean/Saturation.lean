import Stability

/-! At the last finite budget the layout is immaterial. -/
open Finset
noncomputable section
namespace Robust
variable {n : ℕ} [NeZero n] {g : Data n} {d : ℕ}

theorem loss_mono (hg : Mesh g) {D H : Finset (ZMod n)}
    (hH : H ≠ univ) (hs : D ⊆ H) : loss g D ≤ loss g H := by
  have hD : D ≠ univ := fun he => hH (eq_univ_of_forall fun _ => hs (by simp [he]))
  have hf := roof_model hg hD
  have h := compare hg hf (model_neg hf) hH (c := 0) (by
    intro i hi
    have h' := roof_zero hg hD (fun h => hi (hs h))
    simp [h'])
  rw [area_neg, ← roof_area hg hD] at *
  linarith only [h]

theorem full_window (g : Data n) (i : ZMod n) : window g i n = ∑ j, g j := by
  unfold window
  refine sum_bij' (fun k _ => i+k) (fun j _ => (j-i).val) (fun _ _ => mem_univ _)
    (fun _ _ => mem_range.mpr (ZMod.val_lt _)) ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (mem_range.mp hk)]
  · intro j _
    rw [ZMod.natCast_zmod_val, add_sub_cancel]

theorem saturated (hg : Mesh g) (hd : d+1 = n) : worst g d = 1 := by
  have hs : d < n := by omega
  have h (i : ZMod n) : loss g (block i d) = 1 := by
    rw [burst_loss hs, burst, hd, full_window, full_window, hg.2]
    ring
  refine le_antisymm (worst_le fun D hc => ?_) ((h 0).symm.le.trans
    (loss_le _ (block_card _ hs).le))
  obtain ⟨i,_,hi⟩ := exists_of_ssubset (ssubset_univ_iff.mpr (proper hs hc))
  have he : block i d = univ.erase i := by
    apply eq_of_subset_of_card_le
    · exact subset_erase.mpr ⟨subset_univ _,before_block i hs⟩
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, block_card _ hs]
    omega
  rw [← h i]
  refine loss_mono hg (proper hs (block_card _ hs).le) ?_
  rw [he]
  exact subset_erase.mpr ⟨subset_univ _,hi⟩

end Robust
