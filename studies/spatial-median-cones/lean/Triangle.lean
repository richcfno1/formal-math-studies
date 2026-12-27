import Tangency

/-! Two planar arms with prescribed resultant. Degenerate triangles
and zero-length arms are allowed. -/

open Finset
noncomputable section
namespace Spatial
variable {I : Type*} {S : Finset I} {a : I → ℝ} {t r s : ℝ}

theorem triangle_components (hs : 0 ≤ s) (ht : 0 < t)
    (h₁ : r ≤ t+s) (h₂ : s ≤ t+r) (h₃ : t ≤ r+s) :
    ∃ x y : ℝ, x^2+y^2 = r^2 ∧ (t-x)^2+y^2 = s^2 := by
  let x := (r^2+t^2-s^2)/(2*t)
  have he : x*(2*t) = r^2+t^2-s^2 := div_mul_cancel₀ _ (by positivity)
  have hl : -r ≤ x := by
    apply le_of_mul_le_mul_right _ (mul_pos two_pos ht)
    linarith only [he,pow_le_pow_left₀ hs h₂ 2]
  have hu : x ≤ r := by
    apply le_of_mul_le_mul_right _ (mul_pos two_pos ht)
    linarith only [he,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₃)]
  have h : 0 ≤ r^2-x^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  refine ⟨x,Real.sqrt (r^2-x^2),?_,?_⟩
  · rw [Real.sq_sqrt h]
    ring
  rw [Real.sq_sqrt h]
  linarith only [he]

theorem triangle_rotate (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h₁ : r ≤ t+s) (h₂ : s ≤ t+r) (h₃ : t ≤ r+s) :
    ∃ A B C D : ℝ, A^2+B^2 = 1 ∧ C^2+D^2 = 1 ∧ A*r+s*C = t ∧ B*r+s*D = 0 := by
  rcases ht.eq_or_lt with he|ht
  · exact ⟨1,0,-1,0,by norm_num,by norm_num,by linarith,by ring⟩
  rcases hr.eq_or_lt with he|hr
  · exact ⟨1,0,1,0,by norm_num,by norm_num,by linarith,by ring⟩
  rcases hs.eq_or_lt with he|hs
  · exact ⟨1,0,1,0,by norm_num,by norm_num,by linarith,by ring⟩
  obtain ⟨x,y,h₄,h₅⟩ := triangle_components hs.le ht h₁ h₂ h₃
  refine ⟨x/r,y/r,(t-x)/s,-y/s,?_,?_,?_,?_⟩
  · field_simp
    linarith only [h₄]
  · field_simp
    linarith only [h₅]
  · rw [div_mul_cancel₀ _ hr.ne',mul_div_cancel₀ _ hs.ne']
    ring
  rw [div_mul_cancel₀ _ hr.ne',mul_div_cancel₀ _ hs.ne']
  ring

def Annulus (S : Finset I) (a : I → ℝ) (t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ ∑ i ∈ S, a i ∧ ∀ i ∈ S, 2*a i ≤ (∑ j ∈ S, a j) + t

theorem annulus_step [DecidableEq I] {i : I} (hi : i ∉ S) (ha : ∀ j ∈ insert i S, 0 ≤ a j)
    (h : Annulus (insert i S) a t) :
    ∃ r, Annulus S a r ∧ r ≤ t + a i ∧ a i ≤ t + r ∧ t ≤ r + a i := by
  obtain ⟨ht,hu,he⟩ := h
  have h₁ := he i (mem_insert_self i S)
  rw [sum_insert hi] at h₁ hu
  have hx := ha i (mem_insert_self i S)
  have hs : ∀ j ∈ S, 0 ≤ a j := fun j hj => ha j (mem_insert_of_mem hj)
  have hp := sum_nonneg hs
  refine ⟨min (∑ j ∈ S, a j) (t+a i),
    ⟨le_min hp (add_nonneg ht hx),min_le_left _ _,?_⟩,min_le_right _ _,?_,?_⟩
  · intro j hj
    have h₂ := he j (mem_insert_of_mem hj)
    rw [sum_insert hi] at h₂
    have h₃ := single_le_sum hs hj
    rw [← min_add_add_left]
    exact le_min (by linarith) (by linarith)
  · rw [← min_add_add_left]
    exact le_min (by linarith) (by linarith)
  rw [← min_add_add_right]
  exact le_min (by linarith) (by linarith)

end Spatial
