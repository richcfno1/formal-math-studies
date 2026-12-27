import Census
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Transferring cyclic smoothing to the full population mean

A geometric telescope compares two adjusted rewards. Their common
zero-scale limit removes the boundary term.
-/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

open Filter Topology

def adjusted (r A t : ℝ) (g : ZMod m → ℕ) : ℝ :=
  reward r A t g - factor A t * moment r g

theorem reward_limit (ha : Level r A) (hg : Timing g n) :
    Tendsto (fun k : ℕ => reward r A (r^k) g) atTop (𝓝 (n*(1/A))) := by
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one ha.1.1.le ha.1.2
  have hz (z : ℝ) : Tendsto (fun k : ℕ => stock A (r^k*z)) atTop (𝓝 (1/A)) := by
    have h₁ : Tendsto (fun k : ℕ => A-r^k*z) atTop (𝓝 A) := by
      simpa using (tendsto_const_nhds (x := A)).sub (h₀.mul_const z)
    exact (tendsto_const_nhds (x := (1:ℝ))).div h₁ (base_pos ha).ne'
  rw [← census_const hg r (1/A)]
  unfold reward census
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  exact fun _ _ => hz _

theorem adjusted_limit (ha : Level r A) (hg : Timing g n) :
    Tendsto (fun k : ℕ => adjusted r A (r^k) g) atTop (𝓝 (n*(1/A))) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one ha.1.1.le ha.1.2
  have he := ((ht.pow 2).mul_const ((1/A)^3)).mul_const (moment r g)
  simpa [adjusted,factor] using (reward_limit ha hg).sub he

theorem moment_delta (hr : Rate r) (hg : Timing g n) (hh : Timing h n) :
    (1-r^2)*(moment r h-moment r g)=2*(visits r h-visits r g) := by
  rw [mul_sub,moment_law hr hh,moment_law hr hg]
  ring

theorem adjusted_step (ha : Level r A) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) (ht : 0≤t) (hu : t≤1) :
    adjusted r A (r*t) h-adjusted r A (r*t) g ≤ adjusted r A t h-adjusted r A t g := by
  have h₁ := income_bound ha hg hh hs ht hu
  rw [mul_assoc,← mul_left_comm,← moment_delta ha.1 hg hh,
    ← reward_step ha.1 hh,← reward_step ha.1 hg] at h₁
  unfold adjusted factor
  unfold factor at h₁
  linarith only [h₁]

theorem adjusted_order (ha : Level r A) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) : adjusted r A 1 g ≤ adjusted r A 1 h := by
  have h₀ (k : ℕ) : adjusted r A (r^k) h-adjusted r A (r^k) g ≤
      adjusted r A 1 h-adjusted r A 1 g := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      exact (adjusted_step ha hg hh hs (pow_pos ha.1.1 k).le
        (pow_le_one₀ ha.1.1.le ha.1.2.le)).trans ih
  have hh' := le_of_tendsto' ((adjusted_limit ha hh).sub (adjusted_limit ha hg)) h₀
  exact sub_nonneg.mp (by simpa using hh')

theorem mean_comparison (ha : Level r A) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) :
    (1/A)^3*(moment r h-moment r g) ≤ n*(mean r A h-mean r A g) := by
  rw [mul_sub (n:ℝ),total_mean hh,total_mean hg]
  have he := adjusted_order ha hg hh hs
  unfold adjusted factor at he
  linarith

theorem moment_stability (hr : Rate r) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) :
    2*curve r n*(spread h-spread g) ≤ (1-r^n)*(1-r^2)*(moment r h-moment r g) := by
  rw [mul_assoc (1-r^n),moment_delta hr hg hh]
  linarith [smoothing_stability hr hg hh hs]

theorem mean_stability (ha : Level r A) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) :
    2*curve r n*(1/A)^3*(spread h-spread g) ≤
      (1-r^n)*(1-r^2)*n*(mean r A h-mean r A g) := by
  have he := mul_le_mul_of_nonneg_left (moment_stability ha.1 hg hh hs)
    (pow_pos (one_div_pos.mpr (base_pos ha)) 3).le
  have h₀ := sub_pos.mpr (pow_lt_one₀ ha.1.1.le ha.1.2 (show 2≠0 by decide))
  have hh' := mul_le_mul_of_nonneg_left (mean_comparison ha hg hh hs)
    (mul_pos (denominator ha.1 hg) h₀).le
  linarith only [he,hh']


end
end Season
