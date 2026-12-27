import Triangle

/-!
# Exact transverse resultants

The constructors keep the resultant along the first axis. At each
step, rotate a shorter chain rigidly and add one final arm.
-/

open Finset
noncomputable section
namespace Spatial
variable {I : Type*} {S : Finset I} {a : I → ℝ} {t r s : ℝ}

theorem planar_arms (ha : ∀ i ∈ S, 0 ≤ a i) (ht : Annulus S a t) :
    ∃ x y : I → ℝ, (∀ i ∈ S, x i ^ 2 + y i ^ 2 = 1) ∧
      (∑ i ∈ S, a i * x i) = t ∧ (∑ i ∈ S, a i * y i) = 0 := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty =>
    have he : t = 0 := le_antisymm (by simpa using ht.2.1) ht.1
    exact ⟨fun _ => 1,fun _ => 0,by simp [he]⟩
  | @insert i S hi ih =>
    obtain ⟨r,hr,h₁,h₂,h₃⟩ := annulus_step hi ha ht
    obtain ⟨x,y,hxy,hx,hy⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj)) hr
    obtain ⟨A,B,C,D,hab,hcd,hx',hy'⟩ :=
      triangle_rotate hr.1 (ha i (mem_insert_self _ _)) ht.1 h₁ h₂ h₃
    let X j := if j = i then C else A*x j - B*y j
    let Y j := if j = i then D else B*x j + A*y j
    have he (j) (hj : j ∈ S) : j ≠ i := fun he => hi (he ▸ hj)
    refine ⟨X,Y,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa [X,Y] using hcd
      simp only [X,Y,he _ hj,↓reduceIte]
      linear_combination (x j ^ 2 + y j ^ 2)*hab + hxy j hj
    · rw [sum_insert hi]
      have h : ∑ j ∈ S, a j * X j =
          A * (∑ j ∈ S, a j * x j) - B * (∑ j ∈ S, a j * y j) := by
        rw [mul_sum,mul_sum,← sum_sub_distrib]
        apply sum_congr rfl
        intro j hj
        simp only [X,he _ hj,↓reduceIte]
        ring
      rw [h,hx,hy,show X i = C by simp [X]]
      linarith only [hx']
    rw [sum_insert hi]
    have h : ∑ j ∈ S, a j * Y j =
        B * (∑ j ∈ S, a j * x j) + A * (∑ j ∈ S, a j * y j) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      simp only [Y,he _ hj,↓reduceIte]
      ring
    rw [h,hx,hy,show Y i = D by simp [Y]]
    linarith only [hy']

/-- Least possible residual in a transverse plane, also for an empty set. -/
def residual (S : Finset I) (a : I → ℝ) :=
  (insert (0:ℝ) (S.image fun i => 2*a i - ∑ j ∈ S, a j)).max' (insert_nonempty _ _)

theorem residual_nonneg (S : Finset I) (a : I → ℝ) : 0 ≤ residual S a :=
  le_max' _ _ (mem_insert_self _ _)

theorem residual_le (ht : 0 ≤ t) (h : ∀ i ∈ S, 2*a i ≤ (∑ j ∈ S, a j) + t) :
    residual S a ≤ t := by
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  linarith only [h i hi]

theorem residual_attain (ha : ∀ i ∈ S, 0 ≤ a i) : Annulus S a (residual S a) := by
  refine ⟨residual_nonneg S a,residual_le (sum_nonneg ha) ?_,?_⟩
  · exact fun i hi => by linarith only [single_le_sum ha hi]
  intro i hi
  have h : 2*a i - (∑ j ∈ S, a j) ≤ residual S a :=
    le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (fun k => 2*a k - ∑ j ∈ S, a j) hi))
  linarith only [h]

end Spatial
