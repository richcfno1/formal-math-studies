import Dimensions

/-! Remainders at the axial bound. The reports that charge a positive
weight must approach contact with their bounding spheres, and their
resultant becomes approximately axial. -/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Spatial
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Finset I} {w r : I → ℝ} {z n : I → E}
variable {u v m : E} {D B : ℝ}
variable {x y a : E} {s t : ℝ}

def contactLoss (D : ℝ) (u : E) (s : ℝ) (a : E) :=
  ‖a - contact D u (ray (D • u-a))‖^2 + ((D*s)^2-‖a‖^2)

theorem contact_loss_nonneg (ha : ‖a‖ ≤ D*s) (u : E) :
    0 ≤ contactLoss D u s a :=
  add_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) ha 2))

theorem loss_identity (hu : ‖u‖ = 1) (hD : 0 < D) (hs : 0 ≤ s) (ht : s < 1)
    (ha : ‖a‖ ≤ D*s) :
    contactLoss D u s a = D^2*(⟪u,ray (D • u-a)⟫^2-cosine s^2) := by
  let x := ray (D • u-a)
  have hp := ball_away hu hD ht ha
  have hx : ‖x‖ = 1 := ray_norm hp
  have he : ‖D • u-a‖ • x = D • u-a := reconstruct hp
  have h := cap_ball hu hx D ‖D • u-a‖
  rw [he,sub_sub_cancel] at h
  have ht' : a - contact D u x = (D*⟪u,x⟫ - ‖D • u-a‖) • x := by
    rw [contact,sub_smul,he]
    abel
  change ‖a - contact D u x‖^2 + _ = D^2*(⟪u,x⟫^2 - _)
  rw [ht',norm_smul,hx,mul_one,Real.norm_eq_abs,sq_abs,cosine_sq hs ht]
  linarith only [h]

theorem contact_control (hu : ‖u‖ = 1) (hD : 0 < D) (hs : 0 ≤ s) (ht : s < 1)
    (ha : ‖a‖ ≤ D*s) :
    contactLoss D u s a ≤ 2*D^2*(⟪u,ray (D • u-a)⟫-cosine s) := by
  have h := ray_cap hu hD hs ht ha
  have he := inner_le u (ray (D • u-a))
  rw [hu,h.1,mul_one] at he
  have hl := h.2.trans he
  rw [loss_identity hu hD hs ht ha]
  have hp : 0 ≤ 2-(⟪u,ray (D • u-a)⟫+cosine s) := by linarith only [he,hl]
  linarith only [mul_nonneg (sq_nonneg D) (mul_nonneg (sub_nonneg.mpr h.2) hp)]

theorem axial_force (hu : ‖u‖ = 1) (hw : Data S w r) (hr : Inside S r)
    (hD : 0 < D) (hz : Bounds S r D z) :
    axial S w r ≤ ⟪u,force S w z (D • u)⟫ :=
  axial_bound hw (fun i hi => ray_cap hu hD (hw i hi).2 (hr i hi) (hz i hi))

theorem force_stability (hu : ‖u‖ = 1) (hw : Data S w r) (hr : Inside S r)
    (hD : 0 < D) (hB : 0 ≤ B) (hz : Bounds S r D z) (hm : Held S w z (D • u) B) :
    let F := force S w z (D • u)
    axial S w r ≤ B ∧
    ‖transverse u F‖^2 ≤ B^2-axial S w r ^ 2 ∧
    ∑ i ∈ S, w i * contactLoss D u (r i) (z i) ≤ 2*D^2*(B-axial S w r) := by
  intro F
  have he : ‖F‖ ≤ B := force_of_held (fun i hi => (hw i hi).1) (bounds_away hu hD hr hz) hB hm
  have hn := axial_force hu hw hr hD hz
  have hl : ⟪u,F⟫ ≤ B := (inner_le _ _).trans (by simpa [hu] using he)
  refine ⟨hn.trans hl,?_,?_⟩
  · rw [transverse_sq hu]
    exact sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) he 2)
      (pow_le_pow_left₀ (axial_nonneg hw hr) hn 2)
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_right hl (axial S w r))
    (by positivity : 0 ≤ 2*D^2))
  unfold F force axial
  rw [sum_inner_axis,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i hi
  linarith only [mul_le_mul_of_nonneg_left
    (contact_control hu hD (hw i hi).2 (hr i hi) (hz i hi)) (hw i hi).1]

theorem equality_contact (hu : ‖u‖ = 1) (hw : Data S w r) (hr : Inside S r)
    (hD : 0 < D) (hz : Bounds S r D z) (hm : Held S w z (D • u) (axial S w r))
    {i : I} (hi : i ∈ S) (hp : 0 < w i) :
    ‖z i‖ = D*r i ∧ z i = contact D u (ray (D • u-z i)) := by
  have h := (force_stability hu hw hr hD (axial_nonneg hw hr) hz hm).2.2
  rw [sub_self,mul_zero] at h
  have h₁ := single_le_sum (s := S) (f := fun j => w j * contactLoss D u (r j) (z j))
    (fun j hj => mul_nonneg (hw j hj).1 (contact_loss_nonneg (hz j hj) u)) hi
  have he := nonpos_of_mul_nonpos_right (h₁.trans h) hp
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hz i hi) 2
  unfold contactLoss at he
  have h₃ := sq_nonneg ‖z i - contact D u (ray (D • u-z i))‖
  refine ⟨?_,?_⟩
  · exact (pow_left_inj₀ (norm_nonneg _) ((norm_nonneg _).trans (hz i hi))
      (by decide : 2 ≠ 0)).mp (by linarith only [he,h₂,h₃])
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith only [he,h₂,h₃,norm_nonneg (z i - contact D u (ray (D • u-z i)))]

theorem strict_growth (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, 0 < ‖m-z i‖)
    (B : ℝ) (y : E) :
    loss S w z m + (B-‖force S w z m‖)*‖y-m‖ ≤ loss S w z y + B*‖y-m‖ := by
  have hl := loss_lower hw hz (y-m)
  rw [add_sub_cancel] at hl
  linarith only [hl,(abs_le.mp (abs_real_inner_le_norm (force S w z m) (y-m))).1]

end Spatial
