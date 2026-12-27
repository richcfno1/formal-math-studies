import CylHinges

/-! # Extremal spectra and their rigidity -/

namespace Cylinder
open Finset
variable {k h : ℕ} (A B : Profile k h)

theorem rank_order (hA : ∀ r < k, ∀ t, rankCost A r t ≤ rankCost B r t) :
    Above (k+h) (spectrum A) (spectrum B) := by
  refine ⟨fun t => ?_, tail_equal B A⟩
  have hs := sum_le_sum (s := range k) (fun r hr => hA r (mem_range.mp hr) t)
  have h := (spectral_identity A t).trans (spectral_identity B t).symm
  omega

theorem rank_equality (hA : ∀ r < k, ∀ t, rankCost A r t ≤ rankCost B r t)
    (he : ∀ d ≤ k+h, spectrum A d = spectrum B d) :
    ∀ r < k, ∀ t, rankCost A r t = rankCost B r t := by
  intro r hr t
  have hp : pot (k+h) (spectrum A) t = pot (k+h) (spectrum B) t := by
    refine sum_congr rfl fun d hd => ?_
    rw [he d (Nat.le_of_lt_succ (mem_range.mp hd))]
  have hs := (spectral_identity A t).trans (spectral_identity B t).symm
  rw [hp] at hs
  exact (sum_eq_sum_iff_of_le (fun j hj => hA j (mem_range.mp hj) t)).mp
    (Nat.add_left_cancel hs) r (mem_range.mpr hr)

theorem same_spectrum (he : ∀ r < k, ∀ t, rankCost A r t = rankCost B r t) :
    ∀ d ≤ k+h, spectrum A d = spectrum B d := by
  refine pot_injective fun t => ?_
  have hs := (spectral_identity A t).trans (spectral_identity B t).symm
  have hr : ∑ r ∈ range k, rankCost A r t = ∑ r ∈ range k, rankCost B r t :=
    sum_congr rfl fun r hr => he r (mem_range.mp hr) t
  rw [hr] at hs
  exact Nat.add_right_cancel hs

theorem balanced_order (ha : Balanced A) :
    ∀ r < k, ∀ t, rankCost A r t ≤ rankCost B r t := by
  intro r hr t
  rw [low_exact A ha hr]
  exact hinge_low B r t

theorem packed_order (hh : 0 < h) (hb : Packed B) :
    ∀ r < k, ∀ t, rankCost A r t ≤ rankCost B r t := by
  intro r hr t
  have ha := hinge_high A hr t
  have he := high_exact B hb hr t
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (ha.trans_eq he.symm)) hh

theorem balanced_iff (ha : Balanced A) :
    (∀ d ≤ k+h, spectrum A d = spectrum B d) ↔ Balanced B := by
  constructor
  · intro he
    apply low_rigid
    intro r hr t
    exact (rank_equality A B (balanced_order A B ha) he r hr t).symm.trans (low_exact A ha hr t)
  · intro hb
    exact same_spectrum A B fun r hr t =>
      (low_exact A ha hr t).trans (low_exact B hb hr t).symm

theorem packed_iff (hh : 0 < h) (hb : Packed B) :
    (∀ d ≤ k+h, spectrum A d = spectrum B d) ↔ Packed A := by
  constructor
  · intro he
    apply high_rigid A hh
    intro r hr
    rw [rank_equality A B (packed_order A B hh hb) he r hr]
    have h := high_exact B hb hr (r+1)
    rwa [Nat.add_sub_cancel_left, min_eq_left hh, one_mul, mul_one] at h
  · intro ha
    exact same_spectrum A B fun r hr t => le_antisymm
      (packed_order A B hh hb _ hr t) (packed_order B A hh ha _ hr t)

/-- Number of unit parts in one period, via adjacent marked sites. -/
theorem unit_count (hk : 2 ≤ k) :
    spectrum A 1 + rankCost A 1 2 = k := by
  have he : hits A 1 = rankCost A 1 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem 1 (mem_range.mpr hk)]
    · unfold arc
      split <;> omega
    · intro r _ hr
      apply ite_eq_right
      by_cases hr0 : r = 0
      · simp [hr0, arc, gaps]
      unfold arc
      omega
  rw [← he]
  exact spectrum_hits A (by omega)

theorem packed_unit (hk : 2 ≤ k) (hh : 0 < h) (ha : Packed A) : spectrum A 1 = 1 := by
  have he := high_exact A ha (show 1 < k by omega) 2
  rw [show 2-1=1 by rfl, min_eq_left hh, one_mul, one_mul, mul_one] at he
  have he' : (rankCost A 1 2 + 1) * h = k * h := by
    rw [add_mul, one_mul, mul_comm _ h]
    exact he
  have := Nat.mul_right_cancel hh he'
  have := unit_count A hk
  omega

theorem packed_two (hk : 2 ≤ k) (hh : 2 ≤ h) (ha : Packed A) : spectrum A 2 = 2 := by
  have he : hits A 2 + 2 = k := by
    rcases eq_or_lt_of_le hk with hk' | hk'
    · have hz : hits A 2 = 0 := by
        refine sum_eq_zero fun i hi => sum_eq_zero fun r hr => ite_eq_right ?_
        have hr' := mem_range.mp hr
        have hh' := ha r hr' i (mem_range.mp hi)
        by_cases hr0 : r = 0
        · simp [hr0, arc, gaps]
        unfold arc
        omega
      omega
    have he : hits A 2 = rankCost A 2 3 := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_eq_single_of_mem 2 (mem_range.mpr hk')]
      · unfold arc
        split <;> omega
      · intro r hr hne
        apply ite_eq_right
        have := ha r (mem_range.mp hr) i (mem_range.mp hi)
        by_cases hr0 : r = 0
        · simp [hr0, arc, gaps]
        unfold arc
        omega
    have h0 : 1 ≤ h := by omega
    have ho := high_exact A ha hk' 3
    rw [show 3-2=1 by rfl, min_eq_left h0, one_mul, mul_one] at ho
    rw [he]
    apply Nat.mul_right_cancel h0
    rw [add_mul, mul_comm _ h]
    exact ho
  have := spectrum_hits A (show 2 < k+h by omega)
  omega

theorem packed_from_one (hk : 2 ≤ k) (hh : 0 < h) (hu : spectrum A 1 ≤ 1) : Packed A := by
  have hs (i : ℕ) : gaps A i 1 = 0 ∨ gaps A i 1 = h := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : k ≤ i
      · have hp := gap_period A (i-k) 1
        rw [Nat.sub_add_cancel hi] at hp
        rw [hp]
        exact ih _ (by omega)
      have hl (j : ℕ) (_ : j ∈ range k) : h * (2 - arc A j 1) + gaps A j 1 ≤ h := by
        have ha := gap_limit A j (show 1 ≤ k by omega)
        by_cases h0 : gaps A j 1 = 0
        · simp [arc, h0]
        rw [show 2 - arc A j 1 = 0 by unfold arc; omega, mul_zero, zero_add]
        exact ha
      have he : h * rankCost A 1 2 + h = k*h := by
        have hh' := hinge_high A (show 1 < k by omega) 2
        rw [show 2-1=1 by rfl, min_eq_left hh, one_mul, one_mul, mul_one] at hh'
        refine le_antisymm hh' ?_
        have hcount := unit_count A hk
        have he := Nat.mul_le_mul_right h (show k ≤ rankCost A 1 2 + 1 by omega)
        rwa [add_mul, one_mul, mul_comm (rankCost A 1 2) h] at he
      have hh' : ∑ j ∈ range k, (h * (2 - arc A j 1) + gaps A j 1) = ∑ _j ∈ range k, h := by
        rw [sum_add_distrib, ← mul_sum, gap_sum, sum_const, card_range, smul_eq_mul, one_mul]
        exact he
      have heq := (sum_eq_sum_iff_of_le hl).mp hh' i (mem_range.mpr (by omega))
      by_cases h0 : gaps A i 1 = 0
      · exact Or.inl h0
      rw [show 2 - arc A i 1 = 0 by unfold arc; omega, mul_zero, zero_add] at heq
      exact Or.inr heq
  intro r hr i _
  induction r with
  | zero => simp [gaps]
  | succ r ih =>
    have hprev := ih (by omega)
    have hnext := hs (i+r)
    have hb := gap_limit A i hr.le
    rw [gap_join] at hb ⊢
    omega

theorem thin_packed (hk : k = 1 ∨ h = 1) : Packed A := by
  intro r hr i _
  rcases hk with hk | hh
  · simp [show r = 0 by omega, gaps]
  have := gap_limit A i hr.le
  omega

end Cylinder
