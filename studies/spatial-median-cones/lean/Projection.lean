import Caps

/-! Moving one force to a tangent contact cannot increase the minimum resultant. -/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Spatial
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Finset I} {w r : I → ℝ} {z n : I → E}
variable {u v m : E} {D B : ℝ}
variable {x y a : E} {s t : ℝ}

def Side (u v : E) : Prop := ‖v‖ = 1 ∧ ⟪u,v⟫ = 0

def transverse (u x : E) := x - ⟪u,x⟫ • u

def tangent (u : E) (s : ℝ) (v : E) := cosine s • u + s • v

theorem transverse_orthogonal (hu : ‖u‖ = 1) (x : E) : ⟪u,transverse u x⟫ = 0 := by
  rw [transverse,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  ring

theorem transverse_inner (hu : ‖u‖ = 1) (x y : E) :
    ⟪x,y⟫ = ⟪u,x⟫*⟪u,y⟫ + ⟪transverse u x,transverse u y⟫ := by
  rw [show transverse u x = x-⟪u,x⟫ • u from rfl,inner_sub_left,real_inner_smul_left,
    transverse_orthogonal hu,transverse,inner_sub_right,real_inner_smul_right,real_inner_comm u x]
  ring

theorem transverse_sq (hu : ‖u‖ = 1) (x : E) :
    ‖transverse u x‖^2 = ‖x‖^2 - ⟪u,x⟫^2 := by
  have he := transverse_inner hu x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  linarith only [he]

theorem transverse_cap (hu : ‖u‖ = 1) (hx : Cap u s x) (hs : 0 ≤ s) (ht : s < 1) :
    ‖transverse u x‖ ≤ s := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) hs (by decide : 2 ≠ 0)).mp
  rw [transverse_sq hu,hx.1]
  have h := pow_le_pow_left₀ (cosine_pos hs ht).le hx.2 2
  rw [cosine_sq hs ht] at h
  linarith only [h]

theorem tangent_unit (hu : ‖u‖ = 1) (hv : Side u v) (hs : 0 ≤ s) (ht : s < 1) :
    ‖tangent u s v‖ = 1 := by
  have he : ‖tangent u s v‖^2 = 1 := by
    rw [tangent,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hv.2,
      norm_smul,norm_smul,hu,hv.1,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,cosine_sq hs ht]
    ring
  nlinarith [norm_nonneg (tangent u s v)]

theorem tangent_inner (hu : ‖u‖ = 1) (hv : Side u v) (s : ℝ) :
    ⟪u,tangent u s v⟫ = cosine s := by
  rw [tangent,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hu,hv.2]
  ring

theorem tangent_cap (hu : ‖u‖ = 1) (hv : Side u v) (hs : 0 ≤ s) (ht : s < 1) :
    Cap u s (tangent u s v) :=
  ⟨tangent_unit hu hv hs ht,(tangent_inner hu hv _).ge⟩

theorem opposed (hu : ‖u‖ = 1) (hv : Side u v) (y : E) :
    ∃ z : E, Side u z ∧ ⟪z,y⟫ = -‖transverse u y‖ := by
  let t := transverse u y
  have ht : ⟪u,t⟫ = 0 := transverse_orthogonal hu y
  have he (a : E) (ha : ⟪u,a⟫ = 0) : ⟪a,y⟫ = ⟪a,t⟫ := by
    rw [show t = y-⟪u,y⟫ • u from rfl,inner_sub_right,real_inner_smul_right,
      real_inner_comm u a,ha,mul_zero,sub_zero]
  by_cases h : t = 0
  · refine ⟨v,hv,?_⟩
    change ⟪v,y⟫ = -‖t‖
    rw [he v hv.2,h,inner_zero_right,norm_zero,neg_zero]
  have hp := norm_pos_iff.mpr h
  have hz : ⟪u,-ray t⟫ = 0 := by rw [inner_neg_right,ray,real_inner_smul_right,ht,mul_zero,neg_zero]
  refine ⟨-ray t,⟨by rw [norm_neg,ray_norm hp],hz⟩,?_⟩
  change ⟪-ray t,y⟫ = -‖t‖
  rw [he _ hz,inner_neg_left,ray,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
    inv_mul_cancel₀ hp.ne',one_mul]

theorem push_excess (hu : ‖u‖ = 1) (hv : Side u v) (hx : Cap u s x)
    (hs : 0 ≤ s) (ht : s < 1) (y : E) (ha : 0 ≤ t) :
    ∃ z, Side u z ∧
      ‖y+t • tangent u s z‖^2 + 2*t*⟪u,y⟫*(⟪u,x⟫-cosine s) ≤ ‖y+t • x‖^2 := by
  obtain ⟨z,hz,he⟩ := opposed hu hv y
  have hl : ⟪tangent u s z,y⟫ + ⟪u,y⟫*(⟪u,x⟫-cosine s) ≤ ⟪x,y⟫ := by
    rw [tangent,inner_add_left,real_inner_smul_left,real_inner_smul_left,he,
      transverse_inner hu x y]
    have h := (abs_le.mp ((abs_real_inner_le_norm (transverse u x) (transverse u y)).trans
      (mul_le_mul_of_nonneg_right (transverse_cap hu hx hs ht) (norm_nonneg _)))).1
    linarith only [h]
  refine ⟨z,hz,?_⟩
  rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_right,real_inner_smul_right,
    norm_smul,norm_smul,tangent_unit hu hz hs ht,hx.1,real_inner_comm (tangent u s z) y,
    real_inner_comm x y]
  linarith only [mul_le_mul_of_nonneg_left hl ha]

theorem push_boundary (hu : ‖u‖ = 1) (hv : Side u v) (hx : Cap u s x)
    (hs : 0 ≤ s) (ht : s < 1) (hy : 0 ≤ ⟪u,y⟫) (ha : 0 ≤ t) :
    ∃ z, Side u z ∧ ‖y+t • tangent u s z‖ ≤ ‖y+t • x‖ := by
  obtain ⟨z,hz,he⟩ := push_excess hu hv hx hs ht y ha
  have hp := mul_nonneg (mul_nonneg (mul_nonneg two_pos.le ha) hy) (sub_nonneg.mpr hx.2)
  exact ⟨z,hz,(pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    ((le_add_of_nonneg_right hp).trans he)⟩

end Spatial
