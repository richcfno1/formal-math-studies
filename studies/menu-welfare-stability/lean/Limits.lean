import Offers

/-! The continuum adversary reduces exactly to n left limits. -/

open Filter
open scoped Topology
open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}

theorem payment_nonneg (hr : Ladder r) (hw : ∀ i < k, 0 ≤ w i) :
    0 ≤ payment r w k :=
  sum_nonneg fun i hi => mul_nonneg (hw i (mem_range.mp hi)) (price_pos hr i).le

theorem guarantee_side (hr : Ladder r) (h : Guarantees n (price r n) b r w R)
    (hk : k < n) : R ≤ side b r w (k+1) := by
  have hm := price_strict hr
  have hL : Continuous (fun v => R*v) := continuous_const.mul continuous_id
  have hU : Continuous (quote b r w (k+1)) :=
    continuous_const.add (continuous_const.mul continuous_id)
  apply le_of_mul_le_mul_right _ (price_pos hr (k+1))
  rw [quote_side hr]
  apply le_of_tendsto_of_tendsto (hL.continuousWithinAt
    (s := Set.Iio (price r (k+1)))) hU.continuousWithinAt
  filter_upwards [Ico_mem_nhdsLT (hm (Nat.lt_succ_self k))] with v hv
  have hl := (hm.monotone (Nat.zero_le k)).trans hv.1
  rw [price_zero] at hl
  have hu := hv.2.le.trans (hm.monotone hk)
  exact (h v ⟨hl,hu⟩).trans_eq (quote_interval hr b w hk hv.1 (Or.inl hv.2))

theorem quote_lower (hb : Mix b) (hr : Ladder r) (hw : ∀ i < k, 0 ≤ w i)
    {v : ℝ} (hu : v ≤ price r k) :
    side b r w k * v ≤ quote b r w k v := by
  have hp := mul_nonneg (sub_nonneg.mpr hb.2.le) (payment_nonneg hr hw)
  have h := mul_le_mul_of_nonneg_left hu (div_nonneg hp (price_pos hr k).le)
  rw [div_mul_cancel₀ _ (price_pos hr k).ne'] at h
  unfold side quote
  linarith only [h]

theorem guarantee_iff (hb : Mix b) (hr : Ladder r) (hn : 0 < n)
    (hw : ∀ i < n, 0 ≤ w i) :
    Guarantees n (price r n) b r w R ↔ ∀ i < n, R ≤ side b r w (i+1) := by
  refine ⟨fun h _ => guarantee_side hr h, ?_⟩
  intro h v hv
  obtain ⟨k,hk,hl,hu⟩ := interval_exists (r := r) hn hv.1
  rw [quote_interval hr b w hk hl hu]
  have h0 := zero_le_one.trans hv.1
  have hu' : v ≤ price r (k+1) := hu.elim (fun h => h.le) (fun he => he.symm ▸ hv.2)
  exact (mul_le_mul_of_nonneg_right (h k hk) h0).trans
    (quote_lower hb hr (fun i hi => hw i (hi.trans_le hk)) hu')

theorem side_zero (r w : ℕ → ℝ) (b : ℝ) : side b r w 0 = 0 := by
  simp [side, mass, payment]

def factor (b x : ℝ) := 1-b+b*x

theorem factor_gt (hb : Mix b) {x : ℝ} (hx : 1 < x) : 1 < factor b x := by
  have h := mul_pos hb.1 (sub_pos.mpr hx)
  unfold factor
  linarith only [h]

theorem side_step (hr : Ladder r) (b : ℝ) (w : ℕ → ℝ) (k : ℕ) :
    r k * side b r w (k+1) =
      side b r w k + b * mass w k * (r k - 1) + factor b (r k) * w k := by
  have h := (ratio_pos hr k).ne'
  have hp := (price_pos hr k).ne'
  unfold side factor
  rw [price_step, payment_step, mass_step]
  field_simp
  ring

end Menu
