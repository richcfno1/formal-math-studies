import Arms

/-! Sharp threshold when the orthogonal complement of the axis contains a plane. -/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Spatial
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Finset I} {w r : I → ℝ} {z n : I → E}
variable {u v m : E} {D B : ℝ}
variable {b : I → ℝ} {e : E} {t : ℝ}

def Frame (u v e : E) : Prop := ‖u‖ = 1 ∧ Side u v ∧ Side u e ∧ ⟪v,e⟫ = 0

theorem frame_coeff (hf : Frame u v e) {x y : ℝ} (h : x^2+y^2 = 1) :
    Side u (x • v + y • e) := by
  obtain ⟨_,hv,he,hve⟩ := hf
  constructor
  · have h' : ‖x • v + y • e‖^2 = 1 := by
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hve,norm_smul,norm_smul,
        hv.1,he.1,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
      linarith only [h]
    nlinarith [norm_nonneg (x • v + y • e)]
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hv.2,he.2]
  ring

theorem frame_reach (hf : Frame u v e) (hb : ∀ i ∈ S, 0 ≤ b i) (ht : Annulus S b t) :
    ∃ z : I → E, (∀ i ∈ S, Side u (z i)) ∧ ‖sumVec S b z‖ = t := by
  obtain ⟨x,y,hxy,hx,hy⟩ := planar_arms hb ht
  let z i := x i • v + y i • e
  have h : sumVec S b z = t • v := by
    simp only [sumVec,z,smul_add,smul_smul,sum_add_distrib,← sum_smul,hx,hy,zero_smul,add_zero]
  exact ⟨z,fun i hi => frame_coeff hf (hxy i hi),by
    rw [h,norm_smul,hf.2.1.1,Real.norm_eq_abs,abs_of_nonneg ht.1,mul_one]⟩

theorem norm_sum_unit (hb : ∀ i ∈ S, 0 ≤ b i) (hz : ∀ i ∈ S, ‖z i‖ = 1) :
    ‖sumVec S b z‖ ≤ ∑ i ∈ S, b i := by
  apply (norm_sum_le _ _).trans_eq
  apply sum_congr rfl
  intro i hi
  rw [norm_smul,hz i hi,mul_one,Real.norm_eq_abs,abs_of_nonneg (hb i hi)]

theorem residual_bound (hb : ∀ i ∈ S, 0 ≤ b i) (hz : ∀ i ∈ S, ‖z i‖ = 1) :
    residual S b ≤ ‖sumVec S b z‖ := by
  classical
  apply residual_le (norm_nonneg _)
  intro j hj
  have hs := erase_subset j S
  have he := norm_sum_unit (S := S.erase j) (b := b) (z := z)
    (fun i hi => hb i (hs hi)) (fun i hi => hz i (hs hi))
  have hx : sumVec S b z = sumVec (S.erase j) b z + b j • z j := (sum_erase_add S _ hj).symm
  have h := norm_sub_le (sumVec S b z) (sumVec (S.erase j) b z)
  rw [show sumVec S b z - sumVec (S.erase j) b z = b j • z j by
    rw [hx,add_sub_cancel_left],norm_smul,hz j hj,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (hb j hj)] at h
  linarith only [he,h,sum_erase_add S b hj]

theorem arm_nonneg (hw : Data S w r) (i : I) (hi : i ∈ S) : 0 ≤ arm w r i :=
  mul_nonneg (hw i hi).1 (hw i hi).2

theorem reach_space (hf : Frame u v e) (hw : Data S w r) (hr : Inside S r)
    (hD : 0 < D) (hB : 0 ≤ B) :
    Reach S w r D B u ↔ axial S w r ^ 2 + residual S (arm w r) ^ 2 ≤ B^2 := by
  rw [reach_tangent hf.1 hf.2.1 hw hr hD hB]
  constructor
  · rintro ⟨z,hz,h⟩
    have he := residual_bound (z := z) (arm_nonneg hw) (fun i hi => (hz i hi).1)
    exact le_trans (add_le_add_right (pow_le_pow_left₀ (residual_nonneg _ _) he 2) _) h
  intro h
  obtain ⟨z,hz,he⟩ := frame_reach hf (arm_nonneg hw) (residual_attain (arm_nonneg hw))
  exact ⟨z,hz,by rwa [he]⟩

theorem space_threshold (hf : Frame u v e) (hw : Data S w r)
    (hD : 0 < D) (hB : 0 ≤ B) :
    Reach S w r D B u ↔
      axial (core S r) w r ^ 2 + residual (core S r) (arm w r) ^ 2 ≤
        (B + ∑ i ∈ loose S r, w i)^2 := by
  rw [reduce_core hw hD hf.1 hB,
    reach_space hf (core_data hw) (core_inside S r) hD (loose_pos hw hB)]

end Spatial
