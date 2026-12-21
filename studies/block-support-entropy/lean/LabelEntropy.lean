import Charges
import Prices
import Info

/-! # Entropy of label sets and their unions -/

namespace BlockBound

open Finset

variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [DecidableEq I]

/-- Knowing the second input reveals the first label vector outside its mask. -/
theorem label_lower (S : Ω → Finset I) (hs : Sparse S) :
    info S / 2 ≤ info (joinLabels S) := by
  let f (x : Ω) (i : I) : Bool := decide (i ∈ S x)
  have he : info S ≤ info f := by
    refine info_mono S f ?_
    intro x y h
    ext i
    simpa [f] using congrFun h i
  obtain ⟨w, hp, ht, hl⟩ := charges f
  calc
    _ ≤ info f / 2 := div_le_div_of_nonneg_right he (by norm_num)
    _ = (∑ i, w i) / 2 := by rw [ht]
    _ ≤ mean (fun y => ∑ i, w i * absent S y i) := mask_lower hs w hp
    _ ≤ mean (fun y => info (fun x => joinLabels S (x, y))) := by
      apply mean_le
      intro y
      rw [mask_eq]
      refine (hl _).trans (info_mono _ _ ?_)
      intro x z h
      apply (charge_eq _ _ _).mpr
      intro i hi
      have hn := (mem_sdiff.mp hi).2
      have hmem : i ∈ S x ↔ i ∈ S z := by
        have hm : i ∈ S x ∪ S y ↔ i ∈ S z ∪ S y := by
          change S x ∪ S y = S z ∪ S y at h
          rw [h]
        simpa only [mem_union, hn, or_false] using hm
      simp only [f, hmem]
    _ ≤ _ := info_given (joinLabels S)

/-- There are at most two possibilities for each coordinate. -/
theorem label_upper (S : Ω → Finset I) :
    info S ≤ (Fintype.card I : ℝ) * Real.log 2 := by
  have hp : 0 < ((univ.image S).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (image_nonempty.mpr univ_nonempty))
  have hc : ((univ.image S).card : ℝ) ≤ Fintype.card (Finset I) :=
    Nat.cast_le.mpr (card_le_univ _)
  have h := (info_card S).trans (Real.log_le_log hp hc)
  simpa only [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using h

end BlockBound
