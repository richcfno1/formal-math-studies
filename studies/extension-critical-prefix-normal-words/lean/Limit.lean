import Scale

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

open Filter Topology

def pnw (n : ℕ) := (univ.filter (Normal (n := n))).card
def ecrit (n : ℕ) := (univ.filter (Critical (n := n))).card
def scale (n : ℕ) := Nat.findGreatest (fun k => k^168 ≤ n) n

theorem pnw_pos (n : ℕ) : 0 < pnw n := by
  apply card_pos.mpr
  refine ⟨fun _ => false,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro _ _ _
  simp [ones,digit]

theorem scale_bounds (n : ℕ) : scale n ^ 168 ≤ n ∧ n < (scale n + 1)^168 := by
  constructor
  · exact Nat.findGreatest_spec (P := fun k => k^168 ≤ n) (Nat.zero_le _) (by simp)
  · by_contra! e
    have h := (Nat.le_self_pow (n := 168) (by decide) _).trans e
    exact Nat.findGreatest_is_greatest (P := fun k => k^168 ≤ n)
      (Nat.lt_succ_self (scale n)) h e

theorem scale_tendsto : Tendsto scale atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k^168)] with n h
  exact Nat.le_findGreatest (P := fun j => j^168 ≤ n)
    ((Nat.le_self_pow (by decide) k).trans h) h

set_option maxRecDepth 4500 in
theorem exp_cover : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ exp (scale n) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 168 (one_lt_exp_iff.mpr (show (0:ℝ)<1 by norm_num))
  have b := h.eventually (gt_mem_nhds (show (0:ℝ)<1/2^168 by positivity))
  filter_upwards [scale_tendsto.eventually b,scale_tendsto.eventually (eventually_ge_atTop 1)] with n hn ht
  have r : (n:ℝ) ≤ ((scale n:ℝ)+1)^168 := by exact_mod_cast (scale_bounds n).2.le
  have u : (1:ℝ) ≤ scale n := by exact_mod_cast ht
  apply r.trans
  apply le_trans (pow_le_pow_left₀ (by positivity) (show (scale n:ℝ)+1 ≤ 2*(scale n:ℝ) by linarith) 168)
  rw [mul_pow]
  change (scale n:ℝ)^168 / exp 1 ^ scale n < 1/2^168 at hn
  rw [← exp_natCast_mul,mul_one,div_lt_div_iff₀ (exp_pos _) (by positivity)] at hn
  linarith

theorem quantitative {T : ℕ} (ht : 20000 ≤ T) (fit : T^168 ≤ n) (hn : (n:ℝ) ≤ exp T) :
    (ecrit n:ℝ) / pnw n ≤ 10/(T:ℝ)^21 := by
  have p : 0 < (pnw n:ℝ) := by exact_mod_cast pnw_pos n
  rw [div_le_iff₀ p]
  have h := numeric ht fit hn
  rw [prob_count,prob_count,← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (show (0:ℝ)<2^n by positivity)).mp h

theorem power_bound : ∀ᶠ n : ℕ in atTop, (ecrit n:ℝ) / pnw n ≤ 10/(scale n:ℝ)^21 := by
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop 20000),exp_cover] with n ht hc
  exact quantitative ht (scale_bounds n).1 hc

theorem eighth_power : ∀ᶠ n : ℕ in atTop,
    (n:ℝ) * ((ecrit n:ℝ) / pnw n)^8 ≤ 20^8 := by
  filter_upwards [power_bound,scale_tendsto.eventually (eventually_ge_atTop 20000)] with n hq ht
  have e : (20000:ℝ) ≤ scale n := by exact_mod_cast ht
  have p : (0:ℝ) < scale n := by linarith
  have r : (n:ℝ) ≤ ((scale n:ℝ)+1)^168 := by exact_mod_cast (scale_bounds n).2.le
  have a : ((scale n:ℝ)+1)^21 ≤ 2*(scale n:ℝ)^21 := by
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (show (scale n:ℝ)+1 ≤ (1001/1000)*(scale n:ℝ) by linarith) 21)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have b : ((scale n:ℝ)+1)^21 * ((ecrit n:ℝ) / pnw n) ≤ 20 := by
    apply le_trans (mul_le_mul a hq (by positivity) (by positivity))
    exact le_of_eq (by field_simp; ring)
  refine le_trans (mul_le_mul_of_nonneg_right r (by positivity)) ?_
  rw [show (168:ℕ) = 21*8 by decide,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) b 8

/-- Extension-critical prefix normal words have limiting proportion zero. -/
theorem limit_zero : Tendsto (fun n : ℕ => (ecrit n:ℝ) / pnw n) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (scale n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp scale_tendsto
  have r : Tendsto (fun n => (10:ℝ)/(scale n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [power_bound,scale_tendsto.eventually (eventually_ge_atTop 1)] with n hq ht
  have e : (1:ℝ) ≤ scale n := by exact_mod_cast ht
  exact hq.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) (le_self_pow₀ e (by decide)))

end
end PN
