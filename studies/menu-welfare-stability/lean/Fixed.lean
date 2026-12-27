import Equalizer

/-! Exact fixed-support optimum and rigidity. -/
open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}

theorem slack_control (hb : Mix b) (hr : Ladder r)
    (h : ∀ i < n, R ≤ side b r w (i+1)) (hk : k < n) :
    charge b r w R k ≤ leakage n b r w R := by
  have hh (i) (hi : i ∈ range n) : 0 ≤ charge b r w R i :=
    mul_nonneg (charge_pos hb hr i).le (sub_nonneg.mpr (h i (mem_range.mp hi)))
  have he : R ≤ side b r w n := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.zero_le k).trans_lt hk).ne'
    exact h i (Nat.lt_succ_self _)
  exact (single_le_sum hh (mem_range.mpr hk)).trans
    (le_add_of_nonneg_left (mul_nonneg (mul_pos hb.1 (scale_pos hb hr _)).le
      (sub_nonneg.mpr he)))

theorem leakage_eq (hb : Mix b) (hf : Feasible n V r w) (R : ℝ) :
    leakage n b r w R = (scale b r n-(1-b))*(value b (scale b r n) - R) := by
  simpa only [hf.2.2.2, sub_self, mul_zero, add_zero] using
    (ledger_identity hb hf.1 w R n).symm

theorem fixed_bound (hb : Mix b) (hn : 0 < n) (hf : Feasible n V r w)
    (h : Guarantees n V b r w R) : R ≤ value b (scale b r n) := by
  have h' := leakage_nonneg hb hf.1 hn
    (fun _ hi => guarantee_side hf.1 (hf.2.1.symm ▸ h) hi)
  rw [leakage_eq hb hf] at h'
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h' (denom_pos hb (scale_ge hb hf.1 n)))

theorem zero_leakage (hb : Mix b) (hr : Ladder r)
    (h : ∀ i < n, R ≤ side b r w (i+1)) (hz : leakage n b r w R = 0) (hk : k < n) :
    side b r w (k+1) = R := by
  have h' := (slack_control hb hr h hk).trans_eq hz
  have ho := charge_pos hb hr k
  exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right h' ho)) (h k hk)

theorem weights_unique (hb : Mix b) (hr : Ladder r)
    (h : ∀ i < n, side b r w (i+1) = R) (hk : k < n) :
    w k = weights b R r k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hm : mass w k = mass (weights b R r) k :=
      sum_congr rfl fun j hj => ih j (mem_range.mp hj) ((mem_range.mp hj).trans hk)
    have he : side b r w k = side b r (weights b R r) k := by
      cases k with
      | zero => rw [side_zero, side_zero]
      | succ i => rw [h _ (by omega), weights_side hb hr]
    have hs := side_step hr b w k
    rw [h _ hk, hm, he] at hs
    have hs' := side_step hr b (weights b R r) k
    rw [weights_side hb hr] at hs'
    apply mul_left_cancel₀ (zero_lt_one.trans (factor_gt hb (hr k))).ne'
    linear_combination hs' - hs

theorem fixed_rigidity (hb : Mix b) (hf : Feasible n V r w)
    (h : Guarantees n V b r w (value b (scale b r n))) (hk : k < n) :
    w k = weights b (value b (scale b r n)) r k := by
  apply weights_unique hb hf.1 _ hk
  have h' : Guarantees n (price r n) b r w (value b (scale b r n)) := hf.2.1.symm ▸ h
  refine fun _ hi => zero_leakage hb hf.1 (fun _ hj => guarantee_side hf.1 h' hj) ?_ hi
  rw [leakage_eq hb hf, sub_self, mul_zero]

theorem fixed_optimum (hb : Mix b) (hr : Ladder r) (hn : 0 < n) :
    IsGreatest {R | ∃ w, Feasible n (price r n) r w ∧ Guarantees n (price r n) b r w R}
      (value b (scale b r n)) := by
  refine ⟨⟨_,weights_opt hb hr hn⟩, ?_⟩
  rintro R ⟨w,hf,h⟩
  exact fixed_bound hb hn hf h

end Menu
