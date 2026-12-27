import Spacing

/-! A uniform third-order estimate. The coefficient in the comparison
between mean and reciprocal variance is sharp for each strict pair. -/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

open Filter Topology

def tail (A z : ℝ) : ℝ := z^3*stock A z

def budget (r A : ℝ) (m : ℕ) : ℝ := m*(1/(1-r))^3/(A-1/(1-r))

theorem stock_series {z : ℝ} (hz : z<A) :
    A^3*stock A z = A^2+A*z+z^2+tail A z := by
  have hp := sub_pos.mpr hz
  unfold tail stock
  field_simp
  ring

theorem tail_bound {z B : ℝ} (hz : 0≤z) (hb : z≤B) (h : B<A) :
    0 ≤ tail A z ∧ tail A z ≤ (B^2*stock A B)*z := by
  have hs : stock A z ≤ stock A B :=
    one_div_le_one_div_of_le (sub_pos.mpr h) (sub_le_sub_left hb A)
  have he := mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hz hb 2) hs
    (stock_pos (hb.trans_lt h)).le (sq_nonneg _)) hz
  unfold tail
  exact ⟨mul_nonneg (pow_nonneg hz _) (stock_pos (hb.trans_lt h)).le,by linarith only [he]⟩

theorem tail_census (ha : Level r A) (hg : Timing g n) :
    0 ≤ census r g (tail A) ∧ census r g (tail A) ≤ budget r A m := by
  let B := 1/(1-r)
  let C := B^2*stock A B
  have hb (i : ZMod m) (k : ℕ) : r^k * pulse r g (i+1) ≤ B :=
    (mul_le_of_le_one_left (pulse_positive ha.1 hg _)
      (pow_le_one₀ ha.1.1.le ha.1.2.le)).trans (pulse_bounds ha.1 hg _).2
  have he (i : ZMod m) (k : ℕ) :=
    tail_bound (input_bounds ha hg (i+1) k).1 (hb i k) ha.2
  have h₁ : census r g (fun z => z)=m*B := by
    unfold B
    rw [← mul_div_assoc,mul_one,eq_div_iff (sub_pos.mpr ha.1.2).ne',mul_comm,linear_law ha.1 hg]
  refine ⟨sum_nonneg fun i _ => sum_nonneg fun k _ => (he i k).1,?_⟩
  calc
    census r g (tail A) ≤ census r g (fun z => C*z) :=
      sum_le_sum fun i _ => sum_le_sum fun k _ => (he i k).2
    _ = budget r A m := by
      rw [census_mul,h₁]
      unfold C B stock budget
      ring

theorem mean_series (ha : Level r A) (hg : Timing g n) :
    A^3*(n*mean r A g) =
      n*A^2+A*(m/(1-r))+moment r g+census r g (tail A) := by
  have hz : A^3 * reward r A 1 g =
      census r g (fun z => A^2+A*z+z^2+tail A z) := by
    unfold reward
    rw [← census_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    dsimp only
    rw [one_mul,stock_series (input_bounds ha hg (i+1) k).2]
  rw [total_mean hg,hz,census_add,census_add,census_add,census_const hg,census_mul,
    ← linear_law ha.1 hg,mul_div_cancel_left₀ _ (sub_pos.mpr ha.1.2).ne']
  rfl

theorem mean_expansion (ha : Level r A) (hg : Timing g n) (hh : Timing h n) :
    moment r h - moment r g - budget r A m ≤ A^3 * (n*(mean r A h-mean r A g)) ∧
    A^3 * (n*(mean r A h-mean r A g)) ≤ moment r h - moment r g + budget r A m := by
  rw [mul_sub (n:ℝ),mul_sub (A^3),mean_series ha hh,mean_series ha hg]
  obtain ⟨h₀,h₁⟩ := tail_census ha hg
  obtain ⟨h₂,h₃⟩ := tail_census ha hh
  constructor <;> linarith

theorem budget_limit (m : ℕ) (r : ℝ) :
    Tendsto (fun A => budget r A m) atTop (𝓝 0) := by
  have hh : Tendsto (fun A : ℝ => A-1/(1-r)) atTop atTop := by
    refine tendsto_atTop.2 fun b => (eventually_ge_atTop (b+1/(1-r))).mono ?_
    exact fun _ h => le_sub_iff_add_le.mpr h
  exact tendsto_const_nhds.div_atTop hh

theorem mean_limit (hr : Rate r) (hg : Timing g n) (hh : Timing h n) :
    Tendsto (fun A => A^3 * (n*(mean r A h-mean r A g))) atTop (𝓝 (moment r h - moment r g)) := by
  have hc := tendsto_const_nhds (x := moment r h - moment r g) (f := atTop (α:=ℝ))
  have hl := hc.sub (budget_limit m r)
  have hu := hc.add (budget_limit m r)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    ((eventually_gt_atTop _).mono fun _ ha => (mean_expansion ⟨hr,ha⟩ hg hh).1)
    ((eventually_gt_atTop _).mono fun _ ha => (mean_expansion ⟨hr,ha⟩ hg hh).2)

theorem comparison_sharp (hr : Rate r) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) (hd : ¬ Rotation g h) (c : ℝ) :
    (∀ A, Level r A → c*(moment r h-moment r g) ≤ A^3 * (n*(mean r A h-mean r A g))) ↔
      c ≤ 1 := by
  have hp := sub_pos.mpr (lt_of_le_of_ne (moment_order hr hg hh hs)
    (fun he => hd ((moment_rigid hr hg hh hs).mp he)))
  constructor
  · intro he
    have ht := ge_of_tendsto (mean_limit hr hg hh)
      ((eventually_gt_atTop _).mono fun A ha => he A ⟨hr,ha⟩)
    exact le_of_mul_le_mul_right (by rwa [one_mul]) hp
  · intro hc A ha
    have ht := mul_le_mul_of_nonneg_left (mean_comparison ha hg hh hs) (pow_pos (base_pos ha) 3).le
    rw [← mul_assoc,← mul_pow,mul_one_div_cancel (base_pos ha).ne',one_pow,one_mul] at ht
    exact (mul_le_of_le_one_left hp.le hc).trans ht


end
end Season
