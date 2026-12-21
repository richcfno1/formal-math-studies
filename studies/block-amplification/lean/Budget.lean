import Layers
import Mathlib.Algebra.Module.NatInt

namespace Amplify

open Finset
noncomputable section

/-- A set of two or more sources can pay for both the extra free registers
and the number of source sets from the copies forced to their top row. -/
theorem loss_budget {m r w h f u d a : ℕ}
    (hf : 2 ≤ f) (hm : 1 ≤ m) (hw : w = 8 * (r + 5))
    (hu : u ≤ h + 3) (ha : a ≤ d) (hc : h*w + m * (w / 8) ≤ a) :
    4 * 2 ^ (r*m) * (2 ^ (m*u) * f ^ (d-a)) ≤
      2 ^ (m*h) * f ^ (d-h*w) := by
  have hw' : w/8 = r+5 := by omega
  rw [hw'] at hc
  have over : 2 + r*m + m*u ≤ m*h + m*(r+5) := by
    nlinarith [Nat.mul_le_mul_left m hu]
  have left : 4 * 2 ^ (r*m) * 2 ^ (m*u) ≤ 2 ^ (m*h) * f ^ (m*(r+5)) := by
    rw [show 4 = (2:ℕ)^2 by decide, ← pow_add, ← pow_add]
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) over).trans
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf _)
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ left).trans
  rw [mul_assoc, ← pow_add]
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem frequent_mask_bound {I Ω : Type} [Fintype I]
    (G : I → Finset Ω) (P : Ω → Prop) [DecidablePred P]
    (E : I → Prop) [DecidablePred E] {N : ℕ}
    (hs : ∀ i, (G i).card = N)
    (he : ∀ i, ∀ x ∈ G i, P x → E i)
    (hc : 2 * (univ.filter E).card + 1 ≤ Fintype.card I) :
    2 * (∑ i, ((G i).filter P).card) + N ≤ Fintype.card I * N := by
  have b : (∑ i, ((G i).filter P).card) ≤ ∑ _i ∈ univ.filter E, N := by
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    · exact (card_filter_le _ _).trans (hs i).le
    · rename_i h
      rw [filter_eq_empty_iff.mpr (fun x hx hp => h (he i x hx hp))]
      exact le_rfl
  simp only [sum_const,smul_eq_mul] at b
  apply (Nat.add_le_add (Nat.mul_le_mul_left 2 b) (Nat.le_refl N)).trans
  simpa [add_mul,mul_assoc] using Nat.mul_le_mul_right N hc

end
end Amplify
