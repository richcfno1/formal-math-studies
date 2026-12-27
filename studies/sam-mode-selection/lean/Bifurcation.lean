import Convergence

noncomputable section
namespace Bounce
open scoped RealInnerProductSpace Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Model
variable (P : Model E)
variable {r : ℕ → ℝ} {y : ℕ → E}

def radius (l : ℝ) := P.c * l^2 / (2-P.h*l)

theorem gain_falls {s t l : ℝ} (hs : 0 < s) (hst : s < t) (hl : 0 < l) :
    P.gain t l < P.gain s l :=
  add_lt_add_right (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_left P.cpos hs hst) (sq_pos_of_pos hl)) _

theorem mode {u : E} (hn : u ≠ 0) (hs : P.stationary u) :
    P.h * P.ray u < 2 ∧ 2 < P.gain P.μ (P.ray u) ∧
      P.scale u = P.radius (P.ray u) ∧
      P.ray u ^ 2 * ‖u‖^2 = P.radius (P.ray u)^2 - P.μ^2 := by
  have hl := P.mpos.trans_le (P.ray_bounds hn).1
  have hg := P.stationary_gain hn hs
  have hh : P.h * P.ray u < 2 := by
    unfold gain at hg
    linarith only [hg, mul_pos (div_pos P.cpos (P.scale_pos u)) (sq_pos_of_pos hl)]
  have hr : P.scale u = P.radius (P.ray u) := by
    rw [radius, eq_div_iff (sub_pos.mpr hh).ne']
    unfold gain at hg
    field_simp [(P.scale_pos u).ne'] at hg
    linarith
  refine ⟨hh, hg ▸ P.gain_falls P.smooth (P.scale_strict hn) hl,hr,?_⟩
  rw [← hr, P.scale_sq, P.stationary_eigen hn hs, norm_smul, Real.norm_eq_abs,
    abs_of_pos hl, mul_pow]
  ring

theorem stationary_of_radius {l : ℝ} {x : E} (hl : P.h*l < 2)
    (he : P.H x = l • x) (hs : P.scale x = P.radius l) : P.stationary x := by
  have heq := (eq_div_iff (sub_pos.mpr hl).ne').mp hs
  have hg : P.gain (P.scale x) l = 2 := by
    unfold gain
    field_simp [(P.scale_pos x).ne']
    linarith
  rw [stationary, P.eigen_force he, hg]

theorem make_mode {l : ℝ} {p : E} (hl : 0 < l) (he : P.H p = l • p)
    (hp : ‖p‖ = 1) (hs : P.h*l < 2) (hg : 2 < P.gain P.μ l) :
    ∃ a : ℝ, 0 < a ∧ P.stationary (a • p) ∧ P.scale (a • p) = P.radius l := by
  have hr : P.μ < P.radius l := by
    rw [radius, lt_div_iff₀ (sub_pos.mpr hs)]
    unfold gain at hg
    rw [div_mul_eq_mul_div, ← sub_lt_iff_lt_add', lt_div_iff₀ P.smooth] at hg
    linarith
  have hm := P.smooth.trans hr
  have hd : 0 < P.radius l ^ 2 - P.μ^2 := sub_pos.mpr
    ((sq_lt_sq₀ P.smooth.le hm.le).mpr hr)
  let a := Real.sqrt (P.radius l ^ 2 - P.μ^2) / l
  have ha : 0 < a := div_pos (Real.sqrt_pos.2 hd) hl
  have he' : P.H (a • p) = l • (a • p) := by rw [map_smul,he,smul_comm a]
  have h : P.scale (a • p) = P.radius l := by
    apply (sq_eq_sq₀ (P.scale_pos _).le hm.le).mp
    rw [P.scale_sq, map_smul, he, norm_smul, norm_smul, hp, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hl, abs_of_pos ha, mul_one]
    unfold a
    rw [div_mul_cancel₀ _ hl.ne', Real.sq_sqrt hd.le]
    ring
  exact ⟨a, ha, P.stationary_of_radius hs he' h, h⟩

theorem exact_cycle {u : E} (hu : P.stationary u) (hr : ∀ n, 0 ≤ r n) :
    P.Run r (fun n => (-1 : ℝ)^n • u) := by
  intro n
  have he : P.force ((-1 : ℝ)^n • u) = (2 : ℝ) • ((-1 : ℝ)^n • u) := by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> simp [h,force_neg,show P.force u = _ from hu]
  simp only [pow_succ, mul_smul, neg_one_smul, smul_neg, neg_neg, raw, force_neg, he]
  symm
  rw [inv_smul_eq_iff₀ (by linarith [hr n] : 1+r n ≠ 0)]
  module

theorem zero_iff [FiniteDimensional ℝ E] (hg : 0 < P.gap)
    (hr : ∀ n, 0 ≤ r n) (ha : Antitone r) {p : E}
    (he : P.H p = P.L • p) (hp : ‖p‖ = 1) :
    (∀ x, P.Run r x → Tendsto (phase x) atTop (𝓝 0)) ↔ P.gain P.μ P.L ≤ 2 := by
  constructor
  · intro hz
    by_contra! ht
    obtain ⟨a,ha',hs,_⟩ := P.make_mode P.Lpos he hp (sub_pos.mp hg) ht
    have hx := hz _ (P.exact_cycle hs hr)
    have hc : phase (fun n => (-1 : ℝ)^n • a • p) = fun _ => a • p := by
      funext n
      rcases neg_one_pow_eq_or ℝ n with h|h <;> simp [phase,h]
    rw [hc] at hx
    have h0 : a • p = 0 := tendsto_nhds_unique tendsto_const_nhds hx
    exact (smul_ne_zero ha'.ne' (norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero))) h0
  · intro ht x hx
    obtain ⟨u,hu,hs,_⟩ := P.converge hg hr ha (P.run_phase hx)
    by_cases hn : u = 0
    · rwa [hn] at hu
    have h := (P.mode hn hs).2.1
    rcases (P.ray_bounds hn).2.eq_or_lt with he'|hl
    · rw [he'] at h
      exact False.elim (h.not_ge ht)
    exact False.elim ((h.trans (P.gain_strict P.smooth
      (P.mpos.le.trans (P.ray_bounds hn).1) hl)).not_ge ht)

end Model
end Bounce
