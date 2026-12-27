import Plane

/-! Exhaustive dimension split without assuming finite dimensionality. -/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Spatial
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Finset I} {w r : I → ℝ} {z n : I → E}
variable {u v m : E} {D B : ℝ}
variable {x y a : E} {s t : ℝ}

def Alone (u : E) : Prop := ‖u‖ = 1 ∧ ∀ v : E, ¬ Side u v

theorem unit_axial (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (ht : transverse u x = 0) :
    x = u ∨ x = -u := by
  have he := transverse_sq hu x
  rw [ht,norm_zero,hx] at he
  have h : ⟪u,x⟫ = 1 ∨ ⟪u,x⟫ = -1 := by
    have hf : (⟪u,x⟫-1)*(⟪u,x⟫+1) = 0 := by linarith only [he]
    rcases mul_eq_zero.mp hf with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    exact Or.inr (by linarith only [h])
  have ht' := sub_eq_zero.mp ht
  rcases h with h|h
  · left
    rwa [h,one_smul] at ht'
  right
  rwa [h,neg_one_smul] at ht'

theorem normalize_side (hx : x ≠ 0) (he : ⟪u,x⟫ = 0) : Side u (ray x) :=
  ⟨ray_norm (norm_pos_iff.mpr hx), by rw [ray,real_inner_smul_right,he,mul_zero]⟩

theorem dimension_split (hu : ‖u‖ = 1) :
    Alone u ∨ (∃ v, Plane u v) ∨ ∃ v e, Frame u v e := by
  by_cases hv : ∃ v, Side u v
  · obtain ⟨v,hv⟩ := hv
    by_cases hz : ∀ x : E, Side u x → x = v ∨ x = -v
    · exact Or.inr (Or.inl ⟨v,hu,hv,hz⟩)
    push Not at hz
    obtain ⟨x,hx,ha,hb⟩ := hz
    have ht : transverse v x ≠ 0 := fun he =>
      (unit_axial hv.1 hx.1 he).elim ha hb
    have h₁ : ⟪u,transverse v x⟫ = 0 := by
      rw [transverse,inner_sub_right,real_inner_smul_right,hx.2,hv.2,mul_zero,sub_zero]
    exact Or.inr (Or.inr ⟨v,ray (transverse v x),hu,hv,normalize_side ht h₁,
      (normalize_side ht (transverse_orthogonal hv.1 x)).2⟩)
  exact Or.inl ⟨hu,fun v h => hv ⟨v,h⟩⟩

theorem line_cap (hu : Alone u) (hs : 0 ≤ s) (ht : s < 1) (hx : Cap u s x) : x = u := by
  have he : transverse u x = 0 :=
    by_contra fun h => hu.2 _ (normalize_side h (transverse_orthogonal hu.1 x))
  rcases unit_axial hu.1 hx.1 he with h|h
  · exact h
  have h' := (cosine_pos hs ht).trans_le hx.2
  rw [h,inner_neg_right,real_inner_self_eq_norm_sq,hu.1] at h'
  norm_num at h'

theorem axis_cap (hu : ‖u‖ = 1) (hs : 0 ≤ s) (ht : s < 1) : Cap u s u := by
  refine ⟨hu,?_⟩
  rw [real_inner_self_eq_norm_sq,hu,one_pow]
  nlinarith [cosine_sq hs ht, sq_nonneg s]

theorem axis_total (hu : ‖u‖ = 1) (hw : Data S w r) (he : ∀ i ∈ S, n i = u) :
    ‖sumVec S w n‖ = ∑ i ∈ S, w i := by
  have hi : sumVec S w n = (∑ i ∈ S, w i) • u := by
    rw [sum_smul]
    exact sum_congr rfl fun i hi => by rw [he i hi]
  rw [hi,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun i hi => (hw i hi).1)]

theorem reach_line (hu : Alone u) (hw : Data S w r) (hr : Inside S r)
    (hD : 0 < D) (hB : 0 ≤ B) :
    Reach S w r D B u ↔ (∑ i ∈ S, w i) ≤ B := by
  rw [reach_caps hu.1 hD hB hw hr]
  constructor
  · rintro ⟨n,hn,he⟩
    rwa [axis_total hu.1 hw (fun i hi => line_cap hu (hw i hi).2 (hr i hi) (hn i hi))] at he
  intro h
  exact ⟨fun _ => u,fun i hi => axis_cap hu.1 (hw i hi).2 (hr i hi),
    (axis_total hu.1 hw (fun _ _ => rfl)).trans_le h⟩

theorem line_threshold (hu : Alone u) (hw : Data S w r)
    (hD : 0 < D) (hB : 0 ≤ B) :
    Reach S w r D B u ↔
      (∑ i ∈ core S r, w i) ≤ B + ∑ i ∈ loose S r, w i := by
  rw [reduce_core hw hD hu.1 hB,
    reach_line hu (core_data hw) (core_inside S r) hD (loose_pos hw hB)]

end Spatial
