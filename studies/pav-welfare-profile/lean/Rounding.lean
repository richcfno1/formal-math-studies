import Envelope

/-! Recover an exact welfare certificate at a positive swap tolerance
by using integrality of the *unweighted* welfare sums. -/

namespace Approval
open Finset
noncomputable section

variable {C V : Type} [DecidableEq C] [Fintype V]
variable {A : V → Finset C} {W U : Finset C} {r d k b t : ℕ} {ε : ℝ}

theorem welfare_step (h : b * welfare A W < t * welfare A U) :
    b * welfare A W + 1 ≤ t * welfare A U := by
  have hw (T : Finset C) : welfare A T = ((∑ v, count T (A v) : ℕ) : ℝ) := by
    simp [welfare]
  rw [hw, hw] at h ⊢
  have ht : b * (∑ v, count W (A v)) < t * (∑ v, count U (A v)) := by exact_mod_cast h
  exact_mod_cast Nat.succ_le_of_lt ht

theorem rounded_bound {a : ℕ → ℝ} (h : Shape W U r d) (ha : Regular a) (hd : 0 < d)
    (hw : ∀ j ∈ U \ W, ∀ i ∈ W, score a A (replace W i j) ≤ score a A W + ε)
    (hb : 0 < b) (he : (t : ℝ) = b * profile a r d)
    (ht : b * ((d : ℝ) + (1 - profile a r d) * r) * ε < 1) :
    profile a r d * welfare A U ≤ welfare A W := by
  by_contra! hh
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hs := welfare_step (b := b) (t := t) (A := A) (W := W) (U := U)
    (by rw [he,mul_assoc]; exact mul_lt_mul_of_pos_left hh hb')
  rw [he] at hs
  linarith only [hs, ht, mul_le_mul_of_nonneg_left (approximate_bound h ha hd hw) hb'.le]

theorem pav_rounding (h : Shape W U r d) (hd : 0 < d)
    (hw : ∀ j ∈ U \ W, ∀ i ∈ W, score harm A (replace W i j) ≤ score harm A W + ε)
    (hε : 0 ≤ ε) (ht : (W.card : ℝ)^2 * (W.card + 1 : ℝ) * ε < 1) :
    profile harm r d * welfare A U ≤ welfare A W := by
  obtain ⟨s,hs,he⟩ := profile_attained harm r d
  have hb := base_pos hd r s
  have hm : (top (d+r) s : ℝ) = base r d s * profile harm r d := by
    rw [← he, harmonic_piece hd, mul_div_cancel₀ _ (Nat.cast_pos.mpr hb).ne']
  apply rounded_bound h harm_regular hd hw hb hm
  have hb' : base r d s ≤ W.card * (W.card + 1) := by
    rw [h.1, Nat.mul_add, Nat.mul_one, add_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul hs (Nat.add_le_add_left (min_le_left _ _) _)) _
  have hd' : (d : ℝ) + (1 - profile harm r d) * r ≤ W.card := by
    rw [h.1, Nat.cast_add]
    linarith [mul_nonneg (profile_pos harm_regular hd r).le (Nat.cast_nonneg (α := ℝ) r)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hε) ht
  refine (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg _)).trans ?_
  have hh : (base r d s : ℝ) ≤ W.card * (W.card + 1 : ℝ) := by exact_mod_cast hb'
  exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans_eq (by ring)

end
end Approval
