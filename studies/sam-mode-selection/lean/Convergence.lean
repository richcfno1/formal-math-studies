import Projection

noncomputable section
namespace Bounce
open scoped RealInnerProductSpace Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Model
variable (P : Model E)
variable {r : ℕ → ℝ} {y : ℕ → E}

theorem scale_zero : P.scale 0 = P.μ := by
  simp [scale, Real.sqrt_sq P.smooth.le]

theorem equal_norm {u v : E} (hu : P.stationary u) (hv : P.stationary v)
    (hs : P.scale u = P.scale v) : ‖u‖ = ‖v‖ := by
  by_cases hn : u = 0
  · subst u
    by_cases hm : v = 0
    · rw [hm]
    exact False.elim ((P.scale_strict hm).ne (P.scale_zero.symm.trans hs))
  by_cases hm : v = 0
  · subst v
    exact False.elim ((P.scale_strict hn).ne (hs.trans P.scale_zero).symm)
  have he := congrArg (fun x : ℝ => x^2) hs
  change P.scale u ^ 2 = P.scale v ^ 2 at he
  rw [P.scale_sq, P.scale_sq, P.stationary_eigen hn hu, P.stationary_eigen hm hv,
    P.ray_rigid hu hv hs hn hm, norm_smul, norm_smul, mul_pow, mul_pow] at he
  have hl := P.mpos.trans_le (P.ray_bounds hm).1
  exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).mp
    (mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hl.ne')) (add_left_cancel he))

theorem unique_limit [FiniteDimensional ℝ E] (hg : 0 < P.gap)
    (hr : ∀ n, 0 ≤ r n) (ha : Antitone r) (hy : P.Path r y)
    {u v : E} {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hu : Tendsto (y ∘ φ) atTop (𝓝 u))
    (hψ : StrictMono ψ) (hv : Tendsto (y ∘ ψ) atTop (𝓝 v)) : u = v := by
  obtain ⟨hu',hu₀⟩ := P.cluster hg hr ha hy hφ hu
  obtain ⟨hv',hv₀⟩ := P.cluster hg hr ha hy hψ hv
  have hs := P.scale_rigid hu' hv' (hu₀.trans hv₀.symm)
  have he := P.equal_norm hu' hv' hs
  by_contra hne
  have hn : u ≠ 0 := fun h => hne (h.trans
    (norm_eq_zero.mp (he.symm.trans (norm_eq_zero.mpr h))).symm)
  have hm : v ≠ 0 := fun h => hn (norm_eq_zero.mp (he.trans (norm_eq_zero.mpr h)))
  have hp : P.H (u-v) = P.ray u • (u-v) := by
    rw [map_sub, P.stationary_eigen hn hu', P.stationary_eigen hm hv',
      P.ray_rigid hu' hv' hs hn hm, smul_sub]
  have ht := P.gain_limit (l := P.ray u) (P.scale_pos u) (P.subseq_scale hg hr ha hy hφ hu)
  have hh : (1 : ℝ) < P.gain (P.scale u) (P.ray u) := by
    rw [P.stationary_gain hn hu']
    norm_num
  have hd := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real, he] at hd
  have hpos : 0 < ⟪u,u-v⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, he]
    linarith
  have hneg := P.same_side hp hr hy (P.regularity hg hr ha hy)
    ((ht.eventually_const_lt hh).mono (fun _ e => e.le)) hφ hu hψ hv hpos
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at hneg
  linarith

/-- Every bounded-step trajectory converges, including in a repeated eigenspace. -/
theorem converge [FiniteDimensional ℝ E] (hg : 0 < P.gap)
    (hr : ∀ n, 0 ≤ r n) (ha : Antitone r) (hy : P.Path r y) :
    ∃ u, Tendsto y atTop (𝓝 u) ∧ P.stationary u ∧
      P.potential u = ⨅ n, P.ledger r y n := by
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨B,hB⟩ := P.bounded hg hr ha hy
  have hc := isCompact_closedBall (0:E) B
  obtain ⟨u,_,φ,hφ,hu⟩ := hc.tendsto_subseq hB
  refine ⟨u,?_,P.cluster hg hr ha hy hφ hu⟩
  apply hc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hB)
  intro v _ hv
  obtain ⟨ψ,hψ,hv'⟩ := hv.tendsto_subseq
  exact P.unique_limit hg hr ha hy hψ hv' hφ hu

theorem asymptote [FiniteDimensional ℝ E] (hg : 0 < P.gap)
    (hr : ∀ n, 0 ≤ r n) (ha : Antitone r) {x : ℕ → E} (hx : P.Run r x) :
    ∃ u, P.stationary u ∧ Tendsto (fun n => ‖x n - (-1:ℝ)^n • u‖) atTop (𝓝 0) := by
  obtain ⟨u, ht, hs, _⟩ := P.converge hg hr ha (P.run_phase hx)
  refine ⟨u,hs,?_⟩
  have hh := ht.sub (tendsto_const_nhds (x := u))
  rw [sub_self, tendsto_zero_iff_norm_tendsto_zero] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  rcases neg_one_pow_eq_or ℝ n with h | h
  · simp [phase,h]
  · simp only [phase,h,neg_one_smul, sub_neg_eq_add]
    rw [← neg_add', norm_neg]

end Model
end Bounce
