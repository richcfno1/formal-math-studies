import Boundary

/-! Rigidity on a spherical face and perturbation inside a slack ball. -/

noncomputable section
namespace JointReadout

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : I → ℝ} {v : I → E} {x : E}

variable {R t : ℝ} {d b u : E}

theorem projection (h : ‖u‖ = 1) (d : E) : inner ℝ d u ≤ ‖d‖ := by
  simpa [h] using (le_abs_self _).trans (abs_real_inner_le_norm d u)

omit [InnerProductSpace ℝ E] in
theorem split_range (h : split R t d b) : |t| ≤ R := by
  exact abs_le.mpr ⟨by linarith [h.1,norm_nonneg (d+b)], by linarith [h.2,norm_nonneg (d-b)]⟩

theorem ray_sq (h : ‖u‖ = 1) (hd : ‖d‖ ≤ R) :
    ‖d - R • u‖^2 ≤ 2*R*(R - inner ℝ d u) := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,h,Real.norm_eq_abs,mul_one,sq_abs]
  nlinarith [norm_nonneg d]

theorem ray_error (h : ‖u‖ = 1) (s : split R t d b) :
    ‖b - t • u‖^2 ≤ 4*R*(R - inner ℝ d u) := by
  have a := ray_sq h s.1
  have c := ray_sq h s.2
  rw [show d+b-(R+t) • u = (d-R • u) + (b-t • u) by module,
    norm_add_sq_real, inner_add_left] at a
  rw [show d-b-(R-t) • u = (d-R • u) - (b-t • u) by module,
    norm_sub_sq_real, inner_sub_left d b] at c
  have g := (projection h (d+b)).trans s.1
  have j := (projection h (d-b)).trans s.2
  rw [inner_add_left] at g
  rw [inner_sub_left] at j
  obtain ⟨l,k⟩ := abs_le.mp (split_range s)
  linarith only [a,c,sq_nonneg ‖d-R • u‖,
    mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr g),
    mul_nonneg (by linarith : 0 ≤ R+t) (sub_nonneg.mpr j)]

def ray (r : I → ℝ) (v : I → E) (x : E) (i : I) := (r i)⁻¹ • (v i - x)
def Tight (r : I → ℝ) (v : I → E) (x : E) := ∀ i, ‖v i - x‖ = r i

theorem ray_unit (hr : ∀ i, 0 < r i) (h : Tight r v x) (i : I) :
    ‖ray r v x i‖ = 1 := by
  rw [ray,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hr i)).le,h i,inv_mul_cancel₀ (hr i).ne']

theorem ray_normal (hr : ∀ i, 0 < r i) (h : Tight r v x) (i : I) :
    inner ℝ (v i - x) (ray r v x i) = r i := by
  rw [ray,real_inner_smul_right, real_inner_self_eq_norm_sq,h i]
  field_simp [(hr i).ne']

theorem along_ray (hr : 0 < R) (hd : ‖d‖ ≤ R) (ht : |t| ≤ R) :
    split R t d (t • (R⁻¹ • d)) := by
  obtain ⟨a,b⟩ := abs_le.mp ht
  have z : d + t • (R⁻¹ • d) = (1+t/R) • d := by rw [div_eq_mul_inv]; module
  have y : d - t • (R⁻¹ • d) = (1-t/R) • d := by rw [div_eq_mul_inv]; module
  have l : 0 ≤ 1+t/R := by field_simp; linarith
  have k : 0 ≤ 1-t/R := by field_simp; linarith
  unfold split
  rw [z,y,norm_smul,norm_smul,Real.norm_of_nonneg l,Real.norm_of_nonneg k]
  constructor
  · exact (mul_le_mul_of_nonneg_left hd l).trans_eq (by field_simp)
  · exact (mul_le_mul_of_nonneg_left hd k).trans_eq (by field_simp)

theorem radial_iff (hr : ∀ i, 0 < r i) (one : ∑ i, r i = 1) (h : Tight r v x)
    {B : I → E} : Good r v ⟨x,t,B⟩ ↔
    (∀ i, |t| ≤ r i) ∧ B = (fun i => t • ray r v x i) ∧ t • (∑ i, ray r v x i) = 0 := by
  constructor
  · intro g
    have e : B = fun i => t • ray r v x i := by
      funext i
      have w := ray_error (ray_unit hr h i) (g.2.2 i)
      change ‖B i - t • ray r v x i‖^2 ≤ 4*r i*(r i - inner ℝ (v i-x) (ray r v x i)) at w
      rw [ray_normal hr h i, sub_self,mul_zero] at w
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm w (sq_nonneg _))))
    refine ⟨fun i => split_range (g.2.2 i),e,?_⟩
    rw [Finset.smul_sum,← e]
    exact g.2.1
  · rintro ⟨ht,rfl,z⟩
    rw [Finset.smul_sum] at z
    exact ⟨one,z,fun i => along_ray (hr i) (h i).le (ht i)⟩

end JointReadout
