import Dynamics

noncomputable section
namespace Bounce
open scoped RealInnerProductSpace Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Model
variable (P : Model E)

def gain (s l : ℝ) := P.h*l + P.c/s * l^2

def ray (x : E) := ⟪P.H x,x⟫ / ‖x‖^2

theorem ray_bounds {x : E} (hx : x ≠ 0) :
    P.m ≤ P.ray x ∧ P.ray x ≤ P.L := by
  have hh := sq_pos_of_pos (norm_pos_iff.mpr hx)
  exact ⟨(le_div_iff₀ hh).mpr (P.lower x), (div_le_iff₀ hh).mpr
    ((real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (P.upper x) (norm_nonneg _)).trans_eq (by ring)))⟩

theorem eigen_force {x : E} {l : ℝ} (he : P.H x = l • x) :
    P.force x = P.gain (P.scale x) l • x := by
  rw [force, he, map_smul, he, gain]
  module

theorem projection {p : E} {l : ℝ} (he : P.H p = l • p) (x : E) :
    ⟪P.force x, p⟫ = P.gain (P.scale x) l * ⟪x, p⟫ := by
  simp only [force, gain, inner_add_left, real_inner_smul_left, P.sym _ p, he,
    real_inner_smul_right]
  ring

theorem stationary_eigen {x : E} (hx : x ≠ 0) (hs : P.stationary x) :
    P.H x = P.ray x • x := by
  let l := P.ray x
  let d := P.H x - l • x
  have hl := P.mpos.trans_le (P.ray_bounds hx).1
  have ho : ⟪x,d⟫ = 0 := by
    unfold d l ray
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne', real_inner_comm]
    exact sub_self _
  have hd : P.H x = d + l • x := (sub_add_cancel _ _).symm
  have hd₁ : ⟪P.H x, d⟫ = ‖d‖^2 := by
    rw [hd, inner_add_left, real_inner_smul_left, ho, real_inner_self_eq_norm_sq, mul_zero, add_zero]
  have hd₂ : ⟪P.H (P.H x), d⟫ = ⟪P.H d,d⟫ + l * ‖d‖^2 := by
    rw [hd, map_add, map_smul, inner_add_left, real_inner_smul_left, hd₁]
  have ht := congrArg (fun z => ⟪z,d⟫) hs
  simp only [force, inner_add_left, real_inner_smul_left, hd₁, hd₂, ho, mul_zero] at ht
  by_contra h
  have hpos : 0 < ‖d‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  have h₁ := (mul_pos P.mpos hpos).trans_le (P.lower d)
  exact (add_pos (mul_pos P.hpos hpos)
    (mul_pos (div_pos P.cpos (P.scale_pos x)) (add_pos h₁ (mul_pos hl hpos)))).ne' ht

theorem stationary_gain {x : E} (hx : x ≠ 0) (hs : P.stationary x) :
    P.gain (P.scale x) (P.ray x) = 2 :=
  smul_left_injective ℝ hx ((P.eigen_force (P.stationary_eigen hx hs)).symm.trans hs)

theorem stationary_level {x : E} (hs : P.stationary x) :
    2 * P.scale x * P.potential x = -P.c * (P.scale x ^ 2 + P.μ^2) := by
  have he := congrArg (fun z => ⟪z,x⟫) hs
  simp only [force, inner_add_left, real_inner_smul_left, P.sym (P.H x) x,
    real_inner_self_eq_norm_sq] at he
  have ht := congrArg (fun z => P.scale x * z) he
  simp only [mul_add, ← mul_assoc, mul_div_cancel₀ _ (P.scale_pos x).ne'] at ht
  unfold potential loss
  linarith only [ht, congrArg (fun z => P.c * z) (P.scale_sq x)]

theorem level_strict {u v : E} (hu : P.stationary u) (hv : P.stationary v)
    (hs : P.scale u < P.scale v) : P.potential v < P.potential u := by
  have h : P.μ^2 < P.scale u * P.scale v :=
    calc P.μ^2 = P.μ * P.μ := sq _
         _ ≤ P.scale u * P.μ := mul_le_mul_of_nonneg_right (P.scale_ge u) P.smooth.le
         _ < _ := mul_lt_mul_of_pos_left ((P.scale_ge u).trans_lt hs) (P.scale_pos u)
  apply lt_of_mul_lt_mul_left _ (mul_pos (P.scale_pos u) (P.scale_pos v)).le
  have hh := mul_pos (mul_pos P.cpos (sub_pos.mpr hs)) (sub_pos.mpr h)
  linarith only [hh, congrArg (fun z => P.scale v*z) (P.stationary_level hu),
    congrArg (fun z => P.scale u*z) (P.stationary_level hv)]

theorem gain_strict {s u v : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (huv : u < v) :
    P.gain s u < P.gain s v := by
  exact add_lt_add (mul_lt_mul_of_pos_left huv P.hpos)
    (mul_lt_mul_of_pos_left (by nlinarith) (div_pos P.cpos hs))

theorem scale_rigid {u v : E} (hu : P.stationary u) (hv : P.stationary v)
    (he : P.potential u = P.potential v) : P.scale u = P.scale v :=
  le_antisymm (le_of_not_gt fun h => (P.level_strict hv hu h).ne he)
    (le_of_not_gt fun h => (P.level_strict hu hv h).ne he.symm)

theorem ray_rigid {u v : E} (hu : P.stationary u) (hv : P.stationary v)
    (hs : P.scale u = P.scale v) (hn : u ≠ 0) (hm : v ≠ 0) : P.ray u = P.ray v := by
  have h := P.stationary_gain hn hu
  rw [hs] at h
  have h' := h.trans (P.stationary_gain hm hv).symm
  exact le_antisymm
    (le_of_not_gt fun he => (P.gain_strict (P.scale_pos v)
      (P.mpos.le.trans (P.ray_bounds hm).1) he).ne h'.symm)
    (le_of_not_gt fun he => (P.gain_strict (P.scale_pos v)
      (P.mpos.le.trans (P.ray_bounds hn).1) he).ne h')

theorem scale_strict {x : E} (hx : x ≠ 0) : P.μ < P.scale x := by
  have hp := (mul_pos P.mpos (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le (P.lower x)
  have hh : P.H x ≠ 0 := by
    intro he
    rw [he, inner_zero_left] at hp
    exact lt_irrefl _ hp
  nlinarith only [P.scale_sq x, P.scale_pos x, P.smooth,
    sq_pos_of_pos (norm_pos_iff.mpr hh)]

end Model
end Bounce
