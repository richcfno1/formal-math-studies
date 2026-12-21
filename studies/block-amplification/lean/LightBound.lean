import Light
import LightCode
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace Amplify
open Finset
noncomputable section

variable {V X : Type} [Fintype V] [DecidableEq V] {r m w N : ℕ}

/-- At an unmarked coordinate each product has the original strict deficit.
The marked products cost at most twice the full mass after scaling. -/
theorem light_bound (F : Finset (Finset V)) (S : Fin m → Finset (Fin m))
    (H : Fin r × Fin m → Finset X) (hr : r = 4 * F.card) (hf : 2 ≤ F.card)
    (hm : 1 ≤ m) (rare : ∀ v, 2 * (F.filter fun x => v ∈ x).card < F.card)
    (hs : ∀ i, (H i ×ˢ light F (switches S r w i)).card = N)
    (d : (Fin r × Fin m) × Fin w) (v : V) :
    2 * (∑ i, ((H i ×ˢ light F (switches S r w i)).filter fun x => v ∈ x.2 d).card)
        + N ≤ Fintype.card (Fin r × Fin m) * N := by
  let c (i : Fin r × Fin m) :=
    ((H i ×ˢ light F (switches S r w i)).filter fun x => v ∈ x.2 d).card
  have fp : 0 < F.card := by omega
  have hpoint (i : Fin r × Fin m) :
      2 * c i * F.card + N ≤ F.card * N +
        if d ∈ switches S r w i then 2 * F.card * N else 0 := by
    by_cases hd : d ∈ switches S r w i
    · rw [ite_eq_left hd, add_comm]
      have hc : c i ≤ N := (card_filter_le _ _).trans_eq (hs i)
      refine Nat.add_le_add (Nat.le_mul_of_pos_left N fp) ?_
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_left _ hc
    · rw [ite_eq_right hd, add_zero]
      have hcount : c i * F.card = (F.filter fun x => v ∈ x).card * N := by
        unfold c
        rw [filter_product_right (fun z : ((Fin r × Fin m) × Fin w) → Finset V => v ∈ z d),
          card_product, Nat.mul_assoc,
          light_count F _ hd v, ← hs i, card_product, Nat.mul_left_comm]
      rw [Nat.mul_assoc, hcount, ← Nat.mul_assoc, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (rare v)
  have hsum := sum_le_sum (s := univ) (fun i _ => hpoint i)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← sum_filter] at hsum
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ] at hsum
  have budget :
      (univ.filter fun i => d ∈ switches S r w i).card * (2 * F.card * N) + N * F.card ≤
        Fintype.card (Fin r × Fin m) * N := by
    conv_rhs => rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hr]
    calc
      _ ≤ m * (2 * F.card * N) + m * (N * F.card) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (switch_degree S r w d))
          (Nat.le_mul_of_pos_left _ hm)
      _ = 3 * F.card * m * N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (by decide : 3 ≤ 4)))
  apply Nat.le_of_mul_le_mul_right _ fp
  rw [Nat.add_mul]
  rw [← Nat.mul_assoc (Fintype.card (Fin r × Fin m)) F.card N,
    Nat.mul_right_comm (Fintype.card (Fin r × Fin m)) F.card N] at hsum
  change 2 * (∑ i, c i) * F.card + N * F.card ≤ Fintype.card (Fin r × Fin m) * N * F.card
  omega

end
end Amplify
