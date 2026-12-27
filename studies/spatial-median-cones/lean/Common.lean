import SharpContact

/-!
# Exact radius for reports in a common ball

Every radius D with 0 < D ≤ R can be reached by placing all reports
at the proposed median. Above the ball, scaling isolates a single
dimension-dependent correction on the original weights.
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Spatial
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Finset I} {w r : I → ℝ} {z n : I → E}
variable {u v m : E} {D B : ℝ}
variable {R s : ℝ} {e : E}

theorem discrepancy_scale (S : Finset I) (w : I → ℝ) (hs : 0 ≤ s) :
    discrepancy S (fun i => w i * s) = discrepancy S w * s := by
  have he (T : Finset I) :
      |signedSum S (fun i => w i * s) T| = |signedSum S w T| * s := by
    unfold signedSum
    rw [← sum_mul,← sum_mul,← mul_assoc,← sub_mul,abs_mul,abs_of_nonneg hs]
  apply le_antisymm
  · obtain ⟨T,hT,heq⟩ := best_signs S w
    rw [heq,← he]
    exact discrepancy_le hT _
  obtain ⟨T,hT,heq⟩ := best_signs S (fun i => w i * s)
  rw [heq,he]
  exact mul_le_mul_of_nonneg_right (discrepancy_le hT w) hs

theorem residual_scale (hw : ∀ i ∈ S, 0 ≤ w i) (hs : 0 ≤ s) :
    residual S (fun i => w i * s) = residual S w * s := by
  apply le_antisymm
  · apply residual_le (mul_nonneg (residual_nonneg _ _) hs)
    intro i hi
    rw [← sum_mul,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((residual_attain hw).2.2 i hi) hs
  have he : residual S w ∈ insert (0:ℝ) (S.image fun i => 2*w i - ∑ j ∈ S, w j) :=
    max'_mem _ _
  rcases mem_insert.mp he with he|he
  · rw [he,zero_mul]
    exact residual_nonneg _ _
  obtain ⟨i,hi,he⟩ := mem_image.mp he
  have h := (residual_attain (S := S) (a := fun i => w i * s)
    (fun j hj => mul_nonneg (hw j hj) hs)).2.2 i hi
  rw [← sum_mul] at h
  rw [← he]
  linarith only [h]

theorem radius_ineq (W Q B : ℝ) (hD : 0 < D) (hR : 0 ≤ R) (hr : R < D) :
    (W*cosine (R/D))^2 + (Q*(R/D))^2 ≤ B^2 ↔ (W^2-B^2)*D^2 ≤ (W^2-Q^2)*R^2 := by
  rw [mul_pow,mul_pow,cosine_sq (div_nonneg hR hD.le) ((div_lt_one hD).mpr hr)]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem within (hu : ‖u‖ = 1) (hw : ∀ i ∈ S, 0 ≤ w i) (hD : 0 < D)
    (hB : 0 ≤ B) (hr : D ≤ R) : Reach S w (fun _ => R/D) D B u := by
  rw [reach_iff hB]
  refine ⟨fun _ => D • u,fun _ _ => ?_,fun y => ?_⟩
  · rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos hD,mul_div_cancel₀ _ hD.ne']
    exact hr
  rw [show loss S w (fun _ => D • u) (D • u) = 0 by simp [loss]]
  exact add_nonneg (sum_nonneg fun i hi => mul_nonneg (hw i hi) (norm_nonneg _))
    (mul_nonneg hB (norm_nonneg _))

theorem common_plane (hp : Plane u v) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hD : 0 < D) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    Reach S w (fun _ => R/D) D B u ↔ D ≤ R ∨
      ((∑ i ∈ S, w i)^2-B^2)*D^2 ≤ ((∑ i ∈ S, w i)^2-discrepancy S w ^ 2)*R^2 := by
  by_cases h : D ≤ R
  · exact iff_of_true (within hp.1 hw hD hB h) (Or.inl h)
  have hs := div_nonneg hR hD.le
  rw [or_iff_right h,reach_plane hp (fun i hi => ⟨hw i hi,hs⟩)
    (fun _ _ => (div_lt_one hD).mpr (lt_of_not_ge h)) hD hB,axial,← sum_mul,show arm w (fun _ => R/D) = (fun i => w i * (R/D)) from rfl,
    discrepancy_scale _ _ hs,radius_ineq _ _ _ hD hR (lt_of_not_ge h)]

theorem common_space (hf : Frame u v e) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hD : 0 < D) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    Reach S w (fun _ => R/D) D B u ↔ D ≤ R ∨
      ((∑ i ∈ S, w i)^2-B^2)*D^2 ≤ ((∑ i ∈ S, w i)^2-residual S w ^ 2)*R^2 := by
  by_cases h : D ≤ R
  · exact iff_of_true (within hf.1 hw hD hB h) (Or.inl h)
  have hs := div_nonneg hR hD.le
  rw [or_iff_right h,reach_space hf (fun i hi => ⟨hw i hi,hs⟩)
    (fun _ _ => (div_lt_one hD).mpr (lt_of_not_ge h)) hD hB,axial,← sum_mul,show arm w (fun _ => R/D) = (fun i => w i * (R/D)) from rfl,
    residual_scale hw hs,radius_ineq _ _ _ hD hR (lt_of_not_ge h)]

def outer (W Q R B : ℝ) := max R (Real.sqrt (((W^2-Q^2)*R^2)/(W^2-B^2)))

theorem sharp_radius {W : ℝ} (Q R : ℝ) (hD : 0 < D) (hB : 0 ≤ B) (hb : B < W) :
    D ≤ outer W Q R B ↔ D ≤ R ∨ (W^2-B^2)*D^2 ≤ (W^2-Q^2)*R^2 := by
  have hp : 0 < W^2-B^2 := by nlinarith
  rw [outer,le_max_iff,Real.le_sqrt' hD,le_div_iff₀ hp,mul_comm (D^2)]

end Spatial
