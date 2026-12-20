import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

namespace Capped.Payload
open Finset

variable {J : Type} [Fintype J] [DecidableEq J]

def free (s : ℕ) (T : Finset J) : Finset (J × Finset J) :=
  T ×ˢ (((Finset.univ : Finset J).powersetCard (s+1)).filter fun U => T ⊆ U)

/-- Complementation counts the masks on an odd ground set. -/
theorem free_card (s : ℕ) (h : Fintype.card J = 2*s+1) (T : Finset J) :
    (free s T).card = T.card * (2*s+1 - T.card).choose s := by
  have hc : (((Finset.univ : Finset J).powersetCard (s+1)).filter fun U => T ⊆ U).card =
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

theorem free_single (s : ℕ) (h : Fintype.card J = 2*s+1) (j : J) :
    (free s {j}).card = (2*s).choose s := by
  rw [free_card s h, card_singleton, one_mul, Nat.add_sub_cancel]

theorem choose_step (s t : ℕ) (ht : t < 2*s+1) :
    (2*s+1-t) * (2*s+1-(t+1)).choose s =
      (s+1-t) * (2*s+1-t).choose s := by
  have h := Nat.choose_mul_succ_eq (2*s+1-(t+1)) s
  rw [show 2*s+1-(t+1)+1 = 2*s+1-t by omega,
      show 2*s+1-t-s = s+1-t by omega] at h
  rw [Nat.mul_comm, h, Nat.mul_comm]

theorem free_pair (s : ℕ) (h : Fintype.card J = 2*s+1) (hs : 1 ≤ s)
    (j k : J) (hne : j ≠ k) :
    (free s {j,k}).card = (2*s).choose s := by
  rw [free_card s h, card_pair hne]
  have hh := choose_step s 1 (by omega)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at hh
  exact Nat.eq_of_mul_eq_mul_left hs (by rw [← mul_assoc, Nat.mul_comm s 2]; exact hh)

theorem count_step (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : t ≤ s+1) :
    (t+1) * (2*s+1-(t+1)).choose s ≤ t * (2*s+1-t).choose s := by
  have hk : (t+1) * (s+1-t) ≤ (2*s+1-t) * t := by
    rw [Nat.add_mul, one_mul, show 2*s+1-t = s+1-t+s by omega,
      Nat.add_mul, Nat.mul_comm t (s+1-t)]
    exact Nat.add_le_add_left (show s+1-t ≤ s*t from
      le_trans (by omega : s+1-t ≤ s) (Nat.le_mul_of_pos_right s ht)) _
  apply Nat.le_of_mul_le_mul_left (c := 2*s+1-t) _ (by omega)
  rw [mul_left_comm (2*s+1-t), choose_step s t (by omega), ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hk

theorem free_le (s : ℕ) (h : Fintype.card J = 2*s+1) (hs : 1 ≤ s)
    (T : Finset J) (ht : 2 ≤ T.card) :
    (free s T).card ≤ (2*s).choose s := by
  rw [free_card s h]
  generalize T.card = t at ht ⊢
  induction t, ht using Nat.le_induction with
  | base =>
    simpa only [one_mul,Nat.add_sub_cancel] using count_step s 1 hs (by omega) (by omega)
  | succ t ht ih =>
    by_cases hu : t ≤ s+1
    · exact (count_step s t hs (by omega) hu).trans ih
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2*s+1-(t+1) < s), Nat.mul_zero]
      exact Nat.zero_le _

end Capped.Payload
