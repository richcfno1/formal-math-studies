import Modes
import Dissipation

noncomputable section
namespace Bounce
open scoped RealInnerProductSpace Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Model
variable (P : Model E)
variable {r : ℕ → ℝ} {y : ℕ → E}

/-- Each eigendirection sees the same scale, but its own gain. -/
theorem scalar {p : E} {l : ℝ} (he : P.H p = l • p)
    (hr : ∀ n, 0 ≤ r n) (hy : P.Path r y) (n : ℕ) :
    (1+r n) * ⟪y (n+2),p⟫ =
      (P.gain (P.scale (y (n+1))) l - 1) * ⟪y (n+1),p⟫ + r n * ⟪y n,p⟫ := by
  have h := congrArg (fun z => ⟪z,p⟫) (P.balance (hr n) (hy n))
  simp only [P.projection he, inner_sub_left, inner_add_left, real_inner_smul_left] at h
  linarith only [h]

theorem propagate {d b : ℕ → ℝ} {N : ℕ} {c : ℝ} (hr : ∀ n, 0 ≤ r n)
    (hs : ∀ n, (1+r n) * d (n+2) = (b n - 1)*d (n+1) + r n * d n)
    (hb : ∀ n ≥ N, 1 ≤ b n)
    (hg : ∀ n ≥ N, c ≤ (b n - 1)*c)
    (h0 : c ≤ d N) (h1 : c ≤ d (N+1)) :
    ∀ n ≥ N, c ≤ d n := by
  suffices ∀ n ≥ N, c ≤ d n ∧ c ≤ d (n+1) from fun n hn => (this n hn).1
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨h0,h1⟩
  | succ n hn ih =>
    refine ⟨ih.2, ?_⟩
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg zero_lt_one (hr n))
    rw [hs n, add_mul, one_mul]
    exact add_le_add ((hg n hn).trans (mul_le_mul_of_nonneg_left ih.2
      (sub_nonneg.mpr (hb n hn)))) (mul_le_mul_of_nonneg_left ih.1 (hr n))

theorem gain_limit {s l : ℝ} (hs : 0 < s)
    (ht : Tendsto (fun n => P.scale (y n)) atTop (𝓝 s)) :
    Tendsto (fun n => P.gain (P.scale (y (n+1))) l) atTop (𝓝 (P.gain s l)) := by
  have ht' := (tendsto_add_atTop_iff_nat 1).mpr ht
  exact tendsto_const_nhds.add ((tendsto_const_nhds.div ht' hs.ne').mul_const _)

omit [InnerProductSpace ℝ E] in
theorem adjacent {u : E} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hu : Tendsto (y ∘ φ) atTop (𝓝 u))
    (hreg : Tendsto (fun n => y (n+1) - y n) atTop (𝓝 0)) :
    Tendsto (fun n => y (φ n+1)) atTop (𝓝 u) := by
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using
    (hreg.comp hφ.tendsto_atTop).add hu

theorem same_side {p u v : E} {l : ℝ} (he : P.H p = l • p)
    (hr : ∀ n, 0 ≤ r n) (hy : P.Path r y)
    (hreg : Tendsto (fun n => y (n+1) - y n) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 1 ≤ P.gain (P.scale (y (n+1))) l)
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hu : Tendsto (y ∘ φ) atTop (𝓝 u))
    (hψ : StrictMono ψ) (hv : Tendsto (y ∘ ψ) atTop (𝓝 v))
    (hp : 0 < ⟪u,p⟫) : 0 ≤ ⟪v,p⟫ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  have hu₀ := (hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := p))).eventually_const_lt hp
  have hu₁ := ((adjacent hφ hu hreg).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := p))).eventually_const_lt hp
  obtain ⟨k, hk, h0, h1⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (hu₀.and hu₁)).exists
  have h := propagate (d := fun n => ⟪y n,p⟫) (N := φ k) hr (P.scalar he hr hy)
    (fun n hn => hN n (le_trans hk hn)) (by simp) h0.le h1.le
  exact ge_of_tendsto (hv.inner (𝕜 := ℝ) tendsto_const_nhds)
    ((hψ.tendsto_atTop.eventually (eventually_ge_atTop (φ k))).mono fun n hn => h _ hn)

theorem subseq_scale [FiniteDimensional ℝ E] (hg : 0 < P.gap)
    (hr : ∀ n, 0 ≤ r n) (ha : Antitone r) (hy : P.Path r y)
    {u : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hu : Tendsto (y ∘ φ) atTop (𝓝 u)) :
    Tendsto (fun n => P.scale (y n)) atTop (𝓝 (P.scale u)) := by
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨B,hB⟩ := P.bounded hg hr ha hy
  have hc := isCompact_closedBall (0:E) B
  apply (hc.image P.continuous_scale).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => Set.mem_image_of_mem _ (hB n))
  intro t _ ht
  obtain ⟨ψ,hψ,hv⟩ := ht.tendsto_subseq
  obtain ⟨v,_,χ,hχ,hw⟩ := hc.tendsto_subseq (x := y ∘ ψ) (fun n => hB _)
  have hcu := P.cluster hg hr ha hy hφ hu
  have hcv := P.cluster hg hr ha hy (hψ.comp hχ) hw
  have he : t = P.scale v :=
    tendsto_nhds_unique (hv.comp hχ.tendsto_atTop) ((P.continuous_scale.tendsto v).comp hw)
  exact he.trans (P.scale_rigid hcv.1 hcu.1 (hcv.2.trans hcu.2.symm))

end Model
end Bounce
