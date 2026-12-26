import Energy

noncomputable section
namespace Bounce
open scoped RealInnerProductSpace Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Model
variable (P : Model E)
variable {r : ℕ → ℝ} {y : ℕ → E}

def ledger (r : ℕ → ℝ) (y : ℕ → E) (n : ℕ) := P.energy (r n) (y n) (y (n+1))

theorem charge (hr : ∀ n, 0 ≤ r n) (ha : Antitone r) (hy : P.Path r y) (n : ℕ) :
    P.h * P.m/2 * ‖y (n+2)-y (n+1)‖^2 ≤ P.ledger r y n - P.ledger r y (n+1) :=
  (le_add_of_nonneg_right (mul_nonneg (div_nonneg (hr n) (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg _))).trans (P.descent _ _ _ (hr n) (ha (Nat.le_succ n)) (hy n))

theorem ledger_anti (hr : ∀ n, 0 ≤ r n) (ha : Antitone r) (hy : P.Path r y) :
    Antitone (P.ledger r y) := by
  apply antitone_nat_of_succ_le
  intro n
  have hp := P.hpos
  have hm := P.mpos
  exact sub_nonneg.mp (le_trans (by positivity) (P.charge hr ha hy n))

theorem ledger_bound (hg : 0 < P.gap) (hr : ∀ n, 0 ≤ r n) (y : ℕ → E) (n : ℕ) :
    -P.offset ≤ P.ledger r y n := by
  have hv := P.coercive hg (y n) (y (n+1)) (hr n)
  unfold ledger
  linarith only [hv, mul_nonneg hg.le (sq_nonneg ‖y (n+1)‖)]

theorem ledger_limit (hg : 0 < P.gap) (hr : ∀ n, 0 ≤ r n)
    (ha : Antitone r) (hy : P.Path r y) :
    Tendsto (P.ledger r y) atTop (𝓝 (⨅ n, P.ledger r y n)) := by
  refine tendsto_atTop_ciInf (P.ledger_anti hr ha hy) ⟨-P.offset, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact P.ledger_bound hg hr y n

theorem regularity (hg : 0 < P.gap) (hr : ∀ n, 0 ≤ r n)
    (ha : Antitone r) (hy : P.Path r y) :
    Tendsto (fun n => y (n+1)-y n) atTop (𝓝 0) := by
  have he := P.ledger_limit hg hr ha hy
  have ht := he.sub ((tendsto_add_atTop_iff_nat 1).mpr he)
  rw [sub_self] at ht
  have hp := P.hpos
  have hm := P.mpos
  have hc : 0 < P.h * P.m/2 := by positivity
  have hl := ht.div_const (P.h * P.m/2)
  rw [zero_div] at hl
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs : Tendsto (fun n => ‖y (n+2) - y (n+1)‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun n => sq_nonneg _) (fun n => (le_div_iff₀' hc).mpr (P.charge hr ha hy n))
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem bounded (hg : 0 < P.gap) (hr : ∀ n, 0 ≤ r n)
    (ha : Antitone r) (hy : P.Path r y) :
    ∃ B : ℝ, ∀ n, y n ∈ Metric.closedBall (0 : E) B := by
  let C := (P.ledger r y 0 + P.offset) / (P.gap/4)
  refine ⟨max ‖y 0‖ (Real.sqrt C), ?_⟩
  intro n
  rw [Metric.mem_closedBall, dist_zero_right]
  cases n with
  | zero => exact le_max_left _ _
  | succ n =>
    apply le_trans _ (le_max_right _ _)
    have h : ‖y (n+1)‖^2 ≤ C := by
      apply (le_div_iff₀' (show 0 < P.gap/4 by positivity)).mpr
      exact (P.coercive hg _ _ (hr n)).trans
        (add_le_add (P.ledger_anti hr ha hy (Nat.zero_le n)) le_rfl)
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans h)).mpr h

theorem schedule_limit (hr : ∀ n, 0 ≤ r n) (ha : Antitone r) :
    Tendsto r atTop (𝓝 (⨅ n, r n)) := by
  refine tendsto_atTop_ciInf ha ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact hr n

theorem cluster (hg : 0 < P.gap) (hr : ∀ n, 0 ≤ r n) (ha : Antitone r) (hy : P.Path r y)
    {u : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hu : Tendsto (y ∘ φ) atTop (𝓝 u)) :
    P.stationary u ∧ P.potential u = ⨅ n, P.ledger r y n := by
  have hreg := P.regularity hg hr ha hy
  have ht := (schedule_limit hr ha).comp hφ.tendsto_atTop
  have hv : Tendsto (fun i => y (φ i+1)) atTop (𝓝 u) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (hreg.comp hφ.tendsto_atTop).add hu
  have hw : Tendsto (fun i => y (φ i+2)) atTop (𝓝 u) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (((tendsto_add_atTop_iff_nat 1).mpr hreg).comp hφ.tendsto_atTop).add hv
  constructor
  · have hl := ((tendsto_const_nhds (x := (1:ℝ)) |>.add ht).smul hw).add hv
    have ht' := (hl.sub (ht.smul hu)).congr'
      (Eventually.of_forall (fun i => (P.balance (hr (φ i)) (hy (φ i))).symm))
    have hh := tendsto_nhds_unique ((P.continuous_force.tendsto u).comp hv) ht'
    unfold stationary
    rw [hh]
    module
  · have hc := ((P.continuous_potential.tendsto u).comp hv).add
      ((ht.div_const 2).mul ((hv.sub hu).norm.pow 2))
    simpa using tendsto_nhds_unique hc ((P.ledger_limit hg hr ha hy).comp hφ.tendsto_atTop)

end Model
end Bounce
