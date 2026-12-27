import Space

/-!
# A one-dimensional transverse space

All transverse directions are signs. The correction is the least
absolute discrepancy over subsets of the labelled reports.
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Spatial
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Finset I} {w r : I → ℝ} {z n : I → E}
variable {u v m : E} {D B : ℝ}
variable {T : Finset I} {b : I → ℝ}

def Plane (u v : E) : Prop :=
  ‖u‖ = 1 ∧ Side u v ∧ ∀ z : E, Side u z → z = v ∨ z = -v

def signedSum (S : Finset I) (b : I → ℝ) (T : Finset I) :=
  2 * (∑ i ∈ T, b i) - ∑ i ∈ S, b i

def discrepancy (S : Finset I) (b : I → ℝ) :=
  (S.powerset.image (fun T => |signedSum S b T|)).min'
    ((powerset_nonempty _).image _)

theorem discrepancy_le (h : T ⊆ S) (b : I → ℝ) :
    discrepancy S b ≤ |signedSum S b T| :=
  min'_le _ _ (mem_image_of_mem (fun T => |signedSum S b T|) (mem_powerset.mpr h))

theorem best_signs (S : Finset I) (b : I → ℝ) :
    ∃ T ⊆ S, discrepancy S b = |signedSum S b T| := by
  have h : discrepancy S b ∈ S.powerset.image (fun T => |signedSum S b T|) := min'_mem _ _
  obtain ⟨T,ht,he⟩ := mem_image.mp h
  exact ⟨T,mem_powerset.mp ht,he.symm⟩

theorem discrepancy_nonneg (S : Finset I) (b : I → ℝ) : 0 ≤ discrepancy S b := by
  obtain ⟨_,_,he⟩ := best_signs S b
  rw [he]
  exact abs_nonneg _

theorem signs_sum (hv : Side u v) (ht : T ⊆ S) (hp : ∀ i ∈ T, z i = v)
    (hm : ∀ i ∈ S, i ∉ T → z i = -v) (b : I → ℝ) :
    ‖sumVec S b z‖ = |signedSum S b T| := by
  classical
  have he : sumVec S b z = signedSum S b T • v := by
    unfold sumVec signedSum
    rw [← sum_sdiff ht,← sum_sdiff (f := b) ht]
    have h₁ : (∑ i ∈ T, b i • z i) = (∑ i ∈ T, b i) • v := by
      rw [sum_smul]
      exact sum_congr rfl fun i hi => by rw [hp i hi]
    have h₂ : (∑ i ∈ S \ T, b i • z i) = (∑ i ∈ S \ T, b i) • (-v) := by
      rw [sum_smul]
      exact sum_congr rfl fun i hi => by rw [hm i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2]
    rw [h₁,h₂,smul_neg,sub_smul,add_smul,two_mul,add_smul]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,hv.1,mul_one]

theorem plane_lower (hp : Plane u v) (hz : ∀ i ∈ S, Side u (z i)) (b : I → ℝ) :
    discrepancy S b ≤ ‖sumVec S b z‖ := by
  classical
  let T := S.filter fun i => z i = v
  have ht : T ⊆ S := filter_subset _ _
  have hm (i) (hi : i ∈ S) (h : i ∉ T) : z i = -v :=
    (hp.2.2 _ (hz i hi)).resolve_left (fun he => h (mem_filter.mpr ⟨hi,he⟩))
  exact (discrepancy_le ht b).trans_eq
    (signs_sum hp.2.1 ht (fun _ hi => (mem_filter.mp hi).2) hm b).symm

theorem plane_attain (hv : Side u v) (S : Finset I) (b : I → ℝ) :
    ∃ z : I → E, (∀ i ∈ S, Side u (z i)) ∧ ‖sumVec S b z‖ = discrepancy S b := by
  classical
  obtain ⟨T,ht,he⟩ := best_signs S b
  let z i := if i ∈ T then v else -v
  have hn : Side u (-v) := ⟨by rw [norm_neg,hv.1],by rw [inner_neg_right,hv.2,neg_zero]⟩
  refine ⟨z,fun i _ => by unfold z; split; exact hv; exact hn,?_⟩
  exact (signs_sum hv ht (fun i hi => by simp [z,hi]) (fun i _ hi => by simp [z,hi]) b).trans he.symm

theorem reach_plane (hp : Plane u v) (hw : Data S w r) (hr : Inside S r)
    (hD : 0 < D) (hB : 0 ≤ B) :
    Reach S w r D B u ↔ axial S w r ^ 2 + discrepancy S (arm w r) ^ 2 ≤ B^2 := by
  rw [reach_tangent hp.1 hp.2.1 hw hr hD hB]
  constructor
  · rintro ⟨z,hz,h⟩
    have he := plane_lower hp hz (arm w r)
    exact le_trans (add_le_add_right (pow_le_pow_left₀ (discrepancy_nonneg _ _) he 2) _) h
  intro h
  obtain ⟨z,hz,he⟩ := plane_attain hp.2.1 S (arm w r)
  exact ⟨z,hz,by rwa [he]⟩

theorem plane_threshold (hp : Plane u v) (hw : Data S w r)
    (hD : 0 < D) (hB : 0 ≤ B) :
    Reach S w r D B u ↔
      axial (core S r) w r ^ 2 + discrepancy (core S r) (arm w r) ^ 2 ≤
        (B + ∑ i ∈ loose S r, w i)^2 := by
  rw [reduce_core hw hD hp.1 hB,
    reach_plane hp (core_data hw) (core_inside S r) hD (loose_pos hw hB)]

end Spatial
