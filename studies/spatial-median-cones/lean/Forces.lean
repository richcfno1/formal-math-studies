import Reports
import Mathlib.Tactic.Abel

/-!
# First-order test from global optimality

Instead of differentiating a sum of norms, use its two supporting
bounds with an explicit quadratic remainder away from the reports.
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Spatial
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Finset I} {w r : I → ℝ} {z n : I → E}
variable {u v m : E} {D B : ℝ}

def ray (x : E) := ‖x‖⁻¹ • x

def sumVec (S : Finset I) (w : I → ℝ) (n : I → E) :=
  ∑ i ∈ S, w i • n i

def force (S : Finset I) (w : I → ℝ) (z : I → E) (m : E) :=
  sumVec S w (fun i => ray (m-z i))

theorem ray_norm {x : E} (hx : 0 < ‖x‖) : ‖ray x‖ = 1 := by
  rw [ray,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']

theorem reconstruct {x : E} (hx : 0 < ‖x‖) : ‖x‖ • ray x = x := by
  rw [ray,smul_smul,mul_inv_cancel₀ hx.ne',one_smul]

theorem ray_smul {t : ℝ} (ht : 0 < t) (hu : ‖u‖ = 1) : ray (t • u) = u := by
  rw [ray,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hu,mul_one,smul_smul,inv_mul_cancel₀ ht.ne',
    one_smul]

theorem inner_le (x y : E) : ⟪x,y⟫ ≤ ‖x‖*‖y‖ :=
  (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem norm_lower {x : E} (hx : 0 < ‖x‖) (y : E) :
    ‖x‖ + ⟪ray x,y⟫ ≤ ‖x+y‖ := by
  have he : ⟪ray x,x⟫ = ‖x‖ := by
    rw [ray,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
      inv_mul_cancel₀ hx.ne',one_mul]
  have h := inner_le (ray x) (x+y)
  rwa [inner_add_right,he,ray_norm hx,one_mul] at h

theorem norm_upper {x : E} (hx : 0 < ‖x‖) (y : E) :
    ‖x+y‖ ≤ ‖x‖ + ⟪ray x,y⟫ + ‖y‖^2/(2*‖x‖) := by
  have he : ‖x‖*⟪ray x,y⟫ = ⟪x,y⟫ := by
    rw [← real_inner_smul_left,reconstruct hx]
  apply le_of_mul_le_mul_left _ (mul_pos two_pos hx)
  rw [mul_add,mul_div_cancel₀ _ (mul_pos two_pos hx).ne']
  linarith only [sq_nonneg (‖x+y‖-‖x‖),norm_add_sq_real x y,he]

theorem loss_lower (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, 0 < ‖m-z i‖) (v : E) :
    loss S w z m + ⟪force S w z m,v⟫ ≤ loss S w z (m+v) := by
  unfold loss force sumVec
  rw [sum_inner,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [real_inner_smul_left,← mul_add,show m+v-z i = m-z i+v by abel]
  exact mul_le_mul_of_nonneg_left (norm_lower (hz i hi) v) (hw i hi)

theorem loss_upper (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, 0 < ‖m-z i‖) (v : E) :
    loss S w z (m+v) ≤ loss S w z m + ⟪force S w z m,v⟫ +
      ‖v‖^2*(∑ i ∈ S, w i/(2*‖m-z i‖)) := by
  unfold loss force sumVec
  rw [sum_inner,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [real_inner_smul_left,show m+v-z i = m-z i+v by abel]
  apply (mul_le_mul_of_nonneg_left (norm_upper (hz i hi) v) (hw i hi)).trans_eq
  ring

theorem held_of_force (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, 0 < ‖m-z i‖)
    (h : ‖force S w z m‖ ≤ B) : Held S w z m B := by
  intro y
  have hl := loss_lower hw hz (y-m)
  rw [add_sub_cancel] at hl
  have hB := (abs_real_inner_le_norm (force S w z m) (y-m)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  linarith only [hl,(abs_le.mp hB).1]

theorem force_of_held (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, 0 < ‖m-z i‖)
    (hB : 0 ≤ B) (h : Held S w z m B) : ‖force S w z m‖ ≤ B := by
  let F := force S w z m
  let c := ∑ i ∈ S, w i/(2*‖m-z i‖)
  have hc : 0 ≤ c := sum_nonneg fun i hi => div_nonneg (hw i hi) (by positivity)
  have ht (t : ℝ) (ht : 0 < t) : ‖F‖^2-B*‖F‖ ≤ t*(‖F‖^2*c) := by
    have h₁ := loss_upper hw hz ((-t) • F)
    have h₂ := h (m + (-t) • F)
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos ht] at h₂
    rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos ht] at h₁
    change _ ≤ _ + -t * ⟪F,F⟫ + _ * c at h₁
    rw [real_inner_self_eq_norm_sq] at h₁
    apply le_of_mul_le_mul_left _ ht
    linarith only [h₁,h₂]
  by_contra! hu
  have hf : B < ‖F‖ := hu
  have ha : 0 < ‖F‖^2-B*‖F‖ := by
    linarith only [mul_pos (sub_pos.mpr hf) (hB.trans_lt hf)]
  let t := (‖F‖^2-B*‖F‖)/(‖F‖^2*c+1)
  have hp : 0 < t := div_pos ha (by positivity)
  have he : t*(‖F‖^2*c+1) = ‖F‖^2-B*‖F‖ := div_mul_cancel₀ _ (by positivity)
  linarith only [ht t hp,hp,he]

end Spatial
