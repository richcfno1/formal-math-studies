import Bifurcation

noncomputable section
namespace Bounce
open scoped RealInnerProductSpace Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Model
variable (P : Model E)
variable {r : ℕ → ℝ} {y : ℕ → E}

theorem unseen {p u : E} {l : ℝ} (he : P.H p = l • p)
    (hs : P.stationary u) (hg : 2 < P.gain (P.scale u) l) : ⟪u,p⟫ = 0 := by
  have h := P.projection he u
  rw [show P.force u = _ from hs, real_inner_smul_left] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left hg.ne

/-- Two positive projections give a barrier against an unstable limit. -/
theorem barrier {p u : E} {l : ℝ} (he : P.H p = l • p)
    (hr : ∀ n, 0 ≤ r n) (hy : P.Path r y) (hu : Tendsto y atTop (𝓝 u))
    (hs : P.stationary u) {N : ℕ}
    (hb : ∀ n ≥ N, 2 ≤ P.gain (P.scale (y (n+1))) l)
    (h₀ : 0 < ⟪y N,p⟫) (h₁ : 0 < ⟪y (N+1),p⟫) :
    P.gain (P.scale u) l ≤ 2 := by
  by_contra! hg
  let c := min ⟪y N,p⟫ ⟪y (N+1),p⟫
  have hc : 0 < c := lt_min h₀ h₁
  have hd := propagate (d := fun n => ⟪y n,p⟫) (N := N) (c := c) hr
    (P.scalar he hr hy) (fun n hn => by linarith [hb n hn])
    (fun n hn => le_mul_of_one_le_left hc.le (by linarith [hb n hn]))
    (min_le_left ..) (min_le_right ..)
  have ht := ge_of_tendsto (hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := p)))
    (eventually_atTop.2 ⟨N,hd⟩)
  rw [P.unseen he hs hg] at ht
  exact hc.not_ge ht

def area (y : ℕ → E) (p q : E) (n : ℕ) :=
  ⟪y n,p⟫ * ⟪y (n+1),q⟫ - ⟪y n,q⟫ * ⟪y (n+1),p⟫

theorem transport {p q : E} {l : ℝ} (hp : P.H p = l • p) (hq : P.H q = l • q)
    (hr : ∀ n, 0 ≤ r n) (hy : P.Path r y) (n : ℕ) :
    (1+r n) * area y p q (n+1) = -r n * area y p q n := by
  unfold area
  linarith only [congrArg (fun z => ⟪y (n+1),p⟫*z) (P.scalar hq hr hy n),
    congrArg (fun z => ⟪y (n+1),q⟫*z) (P.scalar hp hr hy n)]

theorem transverse {p q : E} {l : ℝ} (hp : P.H p = l • p) (hq : P.H q = l • q)
    (hr : ∀ n, 0 < r n) (hy : P.Path r y) (h : area y p q 0 ≠ 0) (n : ℕ) :
    area y p q n ≠ 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro h0
    have ht := P.transport hp hq (fun i => (hr i).le) hy n
    rw [h0,mul_zero] at ht
    exact (mul_ne_zero (neg_ne_zero.mpr (hr n).ne') ih) ht.symm

theorem rank_test {u p q : E} {l : ℝ} (hp : P.H p = l • p) (hq : P.H q = l • q)
    (hr : ∀ n, 0 < r n) (hy : P.Path r y) (hu : Tendsto y atTop (𝓝 u))
    (hs : P.stationary u) (h : area y p q 0 ≠ 0) : P.gain (P.scale u) l ≤ 2 := by
  by_contra! hg
  have ht := P.gain_limit (l := l) (P.scale_pos u) ((P.continuous_scale.tendsto u).comp hu)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_const_lt hg)
  let a := area y p q N
  have ha := sq_pos_of_ne_zero (P.transverse hp hq hr hy h N)
  let w := a • ((⟪y (N+1),q⟫ - ⟪y N,q⟫) • p + (⟪y N,p⟫ - ⟪y (N+1),p⟫) • q)
  have hw : P.H w = l • w := by
    simp only [w, map_smul, map_add, hp, hq]
    module
  apply hg.not_ge (P.barrier hw (fun i => (hr i).le) hy hu hs (N := N)
    (fun n hn => (hN n hn).le) _ _)
  all_goals
    apply lt_of_lt_of_eq ha
    simp only [w, real_inner_smul_right, inner_add_right, a, area]
    ring

theorem identify {u : E} (hs : P.stationary u) (hg : 2 < P.gain P.μ P.L)
    (hb : P.gain (P.scale u) P.L ≤ 2) : u ≠ 0 ∧ P.ray u = P.L := by
  have hn : u ≠ 0 := by
    intro he
    rw [he, P.scale_zero] at hb
    exact hg.not_ge hb
  refine ⟨hn, (P.ray_bounds hn).2.eq_or_lt.resolve_right ?_⟩
  intro hl
  have hh := P.gain_strict (P.scale_pos u) (P.mpos.le.trans (P.ray_bounds hn).1) hl
  rw [P.stationary_gain hn hs] at hh
  exact hh.not_ge hb

theorem top [FiniteDimensional ℝ E] (hg : 0 < P.gap) (hc : 2 < P.gain P.μ P.L)
    (hr : ∀ n, 0 < r n) (ha : Antitone r) (hy : P.Path r y)
    {p q : E} (hp : P.H p = P.L • p) (hq : P.H q = P.L • q) (h : area y p q 0 ≠ 0) :
    ∃ u, Tendsto y atTop (𝓝 u) ∧ u ≠ 0 ∧ P.H u = P.L • u ∧
      P.L^2 * ‖u‖^2 = P.radius P.L ^ 2 - P.μ^2 := by
  obtain ⟨u,hu,hs,_⟩ := P.converge hg (fun i => (hr i).le) ha hy
  obtain ⟨hn,hl⟩ := P.identify hs hc (P.rank_test hp hq hr hy hu hs h)
  refine ⟨u,hu,hn,?_,?_⟩
  · rw [P.stationary_eigen hn hs, hl]
  · rw [← hl]
    exact (P.mode hn hs).2.2.2

end Model
end Bounce
