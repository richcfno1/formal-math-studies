import Plane

/-! Exact fourth- and second-order approaches to two different unique parents. -/

noncomputable section
namespace JointReadout

def weakMove (z : ℝ) : Chart Bloch :=
  ⟨pt 0 (z^2),z/2/4,fun i => (z/2) •
    ![pt 1 0, pt (-1) 0, pt (5/3) 0, pt (-5/3) 0] i⟩

def strongMove (z : ℝ) : Chart Bloch :=
  ⟨pt 0 0,z/2/4,fun i => (z/2) •
    ![pt 0 (-1),pt 0 (-1),pt (1/3) 1,pt (-1/3) 1] i⟩

variable {z : ℝ}

theorem weak_proof (z0 : 0 ≤ z) (h : z ≤ 1/2) :
    Good equal (dimmed (1-z^4) weak) (weakMove z) := by
  have e : z^4 ≤ 1/2 := (pow_le_pow_left₀ z0 h 4).trans (by norm_num)
  have a : z^8 + z^5 ≤ z^4 := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add e h) (pow_nonneg z0 4)]
  have b : 4/9*z^2 ≤ 8/5*(1-z^4)*z^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg z)
    linarith
  have c := pow_nonneg z0 5
  have u : |z/2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨normalized,?_,?_⟩
  · simp [weakMove,Fin.sum_univ_four,pt]
    module
  intro i
  fin_cases i <;> simp [weakMove,weak,dimmed,equal,-one_div] <;>
    apply disk_test u <;> linarith only [a,b,c]

theorem strong_proof (z0 : 0 ≤ z) (h : z ≤ 1/2) :
    Good equal (dimmed (1-z^2) strong) (strongMove z) := by
  have a : z^4 + z^3 ≤ z^2 := by
    have j : z^2 + z ≤ 1 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right j (sq_nonneg z)]
  have c := pow_nonneg z0 3
  have u : |z/2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨normalized,?_,?_⟩
  · simp [strongMove,Fin.sum_univ_four,pt]
    module
  intro i
  fin_cases i <;> simp [strongMove,strong,dimmed,equal,-one_div] <;>
    apply disk_test u <;> linarith only [a,c,sq_nonneg z]

theorem edge_sharp :
    (∃! P, Parent equal (contrast weak) P) ∧
    ∀ z : ℝ, 0 ≤ z → z ≤ 1/2 →
      ∃ P, Parent equal (contrast (dimmed (1-z^4) weak)) P ∧ ∀ i, P.t i = z/8 := by
  refine ⟨(rigidity positive normalized).mpr
    ⟨_,_,weak_contact,weak_tight,weak_unbalanced⟩,?_⟩
  intro z z0 h
  exact ⟨_,into_parent (weak_proof z0 h),fun _ => by simp [table,weakMove]; ring⟩

theorem interior_sharp :
    (∃! P, Parent equal (contrast strong) P) ∧ (∀ i, 2/9 ≤ full i) ∧
    ∀ z : ℝ, 0 ≤ z → z ≤ 1/2 →
      ∃ P, Parent equal (contrast (dimmed (1-z^2) strong)) P ∧ ∀ i, P.t i = z/8 := by
  refine ⟨(rigidity positive normalized).mpr
    ⟨_,_,strong_contact,strong_tight,strong_unbalanced⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [full]
  intro z z0 h
  exact ⟨_,into_parent (strong_proof z0 h),fun _ => by simp [table,strongMove]; ring⟩

end JointReadout
