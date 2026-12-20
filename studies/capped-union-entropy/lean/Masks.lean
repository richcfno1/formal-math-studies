import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

namespace Capped

variable {J : Type} [Fintype J] [DecidableEq J]

def free (s : ℕ) (T : Finset J) : Finset (J × Finset J) :=
  T ×ˢ (((Finset.univ : Finset J).powersetCard s).filter fun U => T ⊆ U)

/-- Complementation counts the masks even when more than s labels are requested. -/
theorem free_card (s : ℕ) (h : Fintype.card J = 2 * s) (T : Finset J) :
    (free s T).card = T.card * (2 * s - T.card).choose s := by
  have hc : (((Finset.univ : Finset J).powersetCard s).filter fun U => T ⊆ U).card =
      (Tᶜ.powersetCard s).card := by
    refine Finset.card_bij' (fun U _ => Uᶜ) (fun V _ => Vᶜ) ?_ ?_ ?_ ?_
    · intro U hU
      obtain ⟨hm, ht⟩ := Finset.mem_filter.mp hU
      have hcard := (Finset.mem_powersetCard.mp hm).2
      exact Finset.mem_powersetCard.mpr
        ⟨compl_le_compl ht, by rw [Finset.card_compl, hcard, h]; omega⟩
    · intro V hV
      obtain ⟨hv, hc⟩ := Finset.mem_powersetCard.mp hV
      have hs : T ≤ Vᶜ := by
        have ht : V ≤ Tᶜ := hv
        simpa using compl_le_compl ht
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_compl, hc, h]; omega⟩, hs⟩
    · intro U _
      exact compl_compl U
    · intro V _
      exact compl_compl V
  rw [free, Finset.card_product, hc, Finset.card_powersetCard, Finset.card_compl, h]

theorem free_single (s : ℕ) (h : Fintype.card J = 2 * s) (j : J) :
    (free s {j}).card = (2 * s - 1).choose (s - 1) := by
  have hj := Finset.card_le_univ ({j} : Finset J)
  rw [Finset.card_singleton, h] at hj
  rw [free_card s h, Finset.card_singleton, one_mul]
  exact Nat.choose_symm_of_eq_add (by omega)

theorem free_pair (s : ℕ) (h : Fintype.card J = 2 * s) (hs : 2 ≤ s)
    (j k : J) (hne : j ≠ k) :
    (free s {j,k}).card = 2 * (2 * s - 2).choose (s - 2) := by
  rw [free_card s h, Finset.card_pair hne]
  exact congrArg (2 * ·) (Nat.choose_symm_of_eq_add (by omega))

theorem choose_step (s t : ℕ) (ht : t < 2 * s) :
    (2 * s - t) * (2 * s - (t + 1)).choose s =
      (s - t) * (2 * s - t).choose s := by
  have h := Nat.choose_mul_succ_eq (2 * s - (t + 1)) s
  rw [show 2 * s - (t + 1) + 1 = 2 * s - t by omega,
      show 2 * s - t - s = s - t by omega] at h
  rw [Nat.mul_comm, h, Nat.mul_comm]

/-- The count strictly decreases from each positive level through the first zero. -/
theorem count_step (s t : ℕ) (ht : 1 ≤ t) (hu : t ≤ s) :
    (t + 1) * (2 * s - (t + 1)).choose s < t * (2 * s - t).choose s := by
  have hk : (t + 1) * (s - t) < (2 * s - t) * t := by
    rw [Nat.add_mul, one_mul, show 2 * s - t = s - t + s by omega,
      Nat.add_mul, Nat.mul_comm t (s - t)]
    exact Nat.add_lt_add_left (show s - t < s * t from
      lt_of_lt_of_le (by omega : s - t < s) (Nat.le_mul_of_pos_right s ht)) _
  apply Nat.lt_of_mul_lt_mul_left (a := 2 * s - t)
  rw [mul_left_comm (2 * s - t), choose_step s t (by omega), ← mul_assoc, ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hk (Nat.choose_pos (by omega))

theorem free_gap (s : ℕ) (h : Fintype.card J = 2 * s) (hs : 2 ≤ s)
    (T : Finset J) (ht : 2 ≤ T.card) :
    (free s T).card < (2 * s - 1).choose (s - 1) := by
  rw [free_card s h, ← Nat.choose_symm_of_eq_add (a := s) (b := s - 1)
    (show 2 * s - 1 = s + (s - 1) by omega)]
  generalize T.card = t at ht ⊢
  induction t, ht using Nat.le_induction with
  | base =>
    simpa only [one_mul] using count_step s 1 (by omega) (by omega)
  | succ t ht ih =>
    by_cases hu : t ≤ s
    · exact (count_step s t (by omega) hu).trans ih
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * s - (t + 1) < s), Nat.mul_zero]
      exact Nat.choose_pos (by omega)

theorem pair_ratio (s : ℕ) (hs : 2 ≤ s) :
    (2 * s - 1) * (2 * (2 * s - 2).choose (s - 2)) =
      (2 * s - 2) * (2 * s - 1).choose (s - 1) := by
  rw [← Nat.choose_symm_of_eq_add (show 2 * s - 2 = s + (s - 2) by omega),
      ← Nat.choose_symm_of_eq_add (show 2 * s - 1 = s + (s - 1) by omega),
      mul_left_comm, choose_step s 1 (by omega), ← mul_assoc,
      show 2 * (s - 1) = 2 * s - 2 by omega]

end Capped
