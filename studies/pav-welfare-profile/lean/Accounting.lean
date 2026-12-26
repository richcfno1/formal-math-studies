import Certificate

/-! The welfare shortfall splits into a ballot term and two swap terms. -/
namespace Approval
open Finset
noncomputable section
variable {C V : Type} [DecidableEq C] [Fintype V]
variable {W U D : Finset C} {a : ℕ → ℝ} {A : V → Finset C} {r d : ℕ} {q : ℝ}

def Shape (W U : Finset C) (r d : ℕ) : Prop :=
  W.card = d+r ∧ U.card = d+r ∧ (W ∩ U).card = r

theorem Shape.left (h : Shape W U r d) : (W \ U).card = d := by
  rw [card_sdiff, inter_comm, h.1, h.2.2, Nat.add_sub_cancel]

theorem Shape.right (h : Shape W U r d) : (U \ W).card = d := by
  rw [card_sdiff, h.2.1, h.2.2, Nat.add_sub_cancel]

theorem Shape.limits (h : Shape W U r d) (B : Finset C) :
    count W B ≤ d + r ∧ count (W ∩ U) B ≤ min r (count W B) ∧ count (U \ W) B ≤ d :=
  ⟨(count_le W B).trans_eq h.1, le_min ((count_le _ B).trans_eq h.2.2)
    (card_le_card (inter_subset_inter inter_subset_left (Subset.refl _))),
   (count_le _ B).trans_eq h.right⟩

def losses (a : ℕ → ℝ) (A : V → Finset C) (W U D : Finset C) : ℝ :=
  ∑ j ∈ U \ W, ∑ i ∈ D, (score a A W - score a A (replace W i j))

def slack (a : ℕ → ℝ) (A : V → Finset C) (W U : Finset C) (r d : ℕ) (q : ℝ) : ℝ :=
  ∑ v, residual a r d q (count W (A v)) (count (W ∩ U) (A v)) (count (U \ W) (A v))

theorem accounting (h : Shape W U r d) (a : ℕ → ℝ) (A : V → Finset C) (q : ℝ) :
    d * (welfare A W - q * welfare A U) = slack a A W U r d q +
      losses a A W U (W \ U) + (1 - q) * losses a A W U (W ∩ U) := by
  have hl (D : Finset C) (hD : D ⊆ W) : losses a A W U D =
      -∑ v, charge a (count W (A v)) (count (U \ W) (A v)) d D.card (count D (A v)) := by
    rw [← h.right, charge_balance hD disjoint_sdiff.symm]
    simp only [losses, ← sum_neg_distrib, neg_sub]
  rw [hl _ sdiff_subset, hl _ inter_subset_left, h.left, h.2.2]
  simp only [slack, welfare, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [count_split (U := U), count_split (W := U) (U := W), inter_comm U W, decompose,
    Nat.cast_add (count (U \ W) _) _]
  ring

theorem slack_nonneg (h : Shape W U r d) (ha : Regular a) (hd : 0 < d)
    (hq : 0 ≤ q) (hc : q ≤ profile a r d) :
    0 ≤ slack a A W U r d q := by
  apply sum_nonneg
  intro v _
  obtain ⟨hs,hy,hz⟩ := h.limits (A v)
  exact residual_nonneg ha hd hq hc hs hy hz

theorem loss_nonneg (hw : Stable a A W) (hD : D ⊆ W) :
    0 ≤ losses a A W U D :=
  sum_nonneg fun _ hj => sum_nonneg fun _ hi =>
    sub_nonneg.mpr (hw _ (hD hi) _ (mem_sdiff.mp hj).2)

theorem stable_bound (h : Shape W U r d) (ha : Regular a) (hd : 0 < d)
    (hw : Stable a A W) : profile a r d * welfare A U ≤ welfare A W := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr hd : (0 : ℝ) < d)
  rw [accounting h a]
  exact add_nonneg (add_nonneg (slack_nonneg h ha hd (profile_pos ha hd _).le le_rfl)
    (loss_nonneg hw sdiff_subset)) (mul_nonneg (sub_nonneg.mpr (profile_le_one ha hd _))
      (loss_nonneg hw inter_subset_left))

end
end Approval
