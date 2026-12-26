import Dynamics

noncomputable section
namespace Bounce
open scoped RealInnerProductSpace Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Model
variable (P : Model E)

/-- Supporting-plane inequality for the smoothed norm. -/
theorem support (v w : E) :
    ⟪P.H v, P.H (w-v)⟫ ≤ P.scale v * (P.scale w - P.scale v) := by
  have hv := P.scale_ge v
  have hw := P.scale_ge w
  have h := mul_nonneg (P.scale_pos v).le (P.scale_pos w).le
  have hh : P.μ^2 + ‖P.H v‖ * ‖P.H w‖ ≤ P.scale v * P.scale w := by
    apply (sq_le_sq₀ (by positivity) h).mp
    rw [mul_pow, P.scale_sq, P.scale_sq]
    nlinarith [sq_nonneg (P.μ * (‖P.H v‖ - ‖P.H w‖))]
  rw [map_sub, inner_sub_right, real_inner_self_eq_norm_sq]
  nlinarith only [hh, P.scale_sq v, real_inner_le_norm (P.H v) (P.H w)]

theorem strong (v w : E) :
    P.loss v + ⟪P.force v, w-v⟫ + P.h * P.m/2 * ‖w-v‖^2 ≤ P.loss w := by
  have hs := mul_le_mul_of_nonneg_left (P.support v w) (div_pos P.cpos (P.scale_pos v)).le
  rw [← mul_assoc, div_mul_cancel₀ _ (P.scale_pos v).ne'] at hs
  have he := mul_le_mul_of_nonneg_left (P.lower (w-v)) P.hpos.le
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, P.sym w v,
    real_inner_comm (P.H v) w] at he
  simp only [loss, force, inner_add_left, real_inner_smul_left, P.sym (P.H v) (w-v)]
  rw [inner_sub_right]
  linarith only [he, hs]

theorem identity (u v w : E) {r : ℝ} (hr : 0 ≤ r) (hw : w = P.step r u v) :
    P.energy r u v - P.energy r v w =
      (P.loss w - P.loss v - ⟪P.force v, w-v⟫) + r/2 * ‖w-u‖^2 := by
  rw [P.balance hr hw]
  simp only [energy, potential, norm_sub_sq_real, inner_sub_left, inner_add_left,
    real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm w v, real_inner_comm w u, real_inner_comm v u]
  ring

theorem descent (u v w : E) {r s : ℝ} (hr : 0 ≤ r) (hs : s ≤ r)
    (hw : w = P.step r u v) :
    P.h * P.m/2 * ‖w-v‖^2 + r/2 * ‖w-u‖^2 ≤ P.energy r u v - P.energy s v w := by
  have hm : P.energy s v w ≤ P.energy r v w := by
    unfold energy
    gcongr
  linarith only [P.identity u v w hr hw, P.strong v w, hm]

def gap : ℝ := 2 - P.h * P.L
def offset : ℝ := P.c * P.μ + (P.c * P.L)^2 / P.gap

theorem coercive (hg : 0 < P.gap) (u v : E) {r : ℝ} (hr : 0 ≤ r) :
    P.gap/4 * ‖v‖^2 ≤ P.energy r u v + P.offset := by
  have hq : ⟪P.H v, v⟫ ≤ P.L * ‖v‖^2 := by
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (P.upper v) (norm_nonneg _)).trans_eq (by ring))
  have hu : P.c * P.L * ‖v‖ ≤ P.gap/4 * ‖v‖^2 + (P.c * P.L)^2/P.gap := by
    apply le_of_mul_le_mul_left _ hg
    rw [mul_add, mul_div_cancel₀ _ hg.ne']
    nlinarith only [sq_nonneg (P.gap * ‖v‖/2 - P.c * P.L)]
  have hd : P.gap/4 * ‖v‖^2 = (2-P.h*P.L)/4 * ‖v‖^2 := rfl
  unfold energy potential loss offset
  linarith only [hu, hd, mul_le_mul_of_nonneg_left hq P.hpos.le,
    mul_le_mul_of_nonneg_left (P.scale_upper v) P.cpos.le,
    mul_nonneg hr (sq_nonneg ‖v-u‖)]

end Model
end Bounce
