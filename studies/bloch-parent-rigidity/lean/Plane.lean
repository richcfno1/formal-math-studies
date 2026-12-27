import Rates
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Two concrete families in the three dimensional Bloch ball. -/

noncomputable section
namespace JointReadout

abbrev Bloch := EuclideanSpace ℝ (Fin 3)

def e₁ : Bloch := EuclideanSpace.single 0 1
def e₂ : Bloch := EuclideanSpace.single 1 1
def pt (a b : ℝ) := (a / 4) • e₁ + (b / 4) • e₂
def equal : I → ℝ := fun _ => 1/4

theorem pt_sq (a b : ℝ) : ‖pt a b‖^2 = (a^2+b^2)/16 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [pt,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  norm_num [e₁,e₂,EuclideanSpace.inner_single_left]
  ring

theorem pt_norm {a b R : ℝ} (hR : 0 ≤ R) (h : a^2+b^2 ≤ R^2) : ‖pt a b‖ ≤ R/4 := by
  nlinarith [pt_sq a b]

theorem normalized : ∑ i, equal i = 1 := by norm_num [equal,Fin.sum_univ_four]
theorem positive (i : I) : 0 < equal i := by norm_num [equal]

theorem disk_test {s a b d t p q : ℝ} (ht : |t| ≤ 1)
    (hp : (s*a+p*t)^2 + (s*b-d+q*t)^2 ≤ (1+t)^2)
    (hm : (s*a-p*t)^2 + (s*b-d-q*t)^2 ≤ (1-t)^2) :
    split (1/4) (t/4) (s • pt a b - pt 0 d) (t • pt p q) := by
  obtain ⟨l,k⟩ := abs_le.mp ht
  constructor
  · rw [show s • pt a b - pt 0 d + t • pt p q = pt (s*a+p*t) (s*b-d+q*t) by
        unfold pt; module, ← add_div]
    exact pt_norm (by linarith) hp
  · rw [show s • pt a b - pt 0 d - t • pt p q = pt (s*a-p*t) (s*b-d-q*t) by
        unfold pt; module, ← sub_div]
    exact pt_norm (by linarith) hm

def weak : I → Bloch :=
  ![pt 1 0, pt (-1) 0, pt (3/5) (4/5), pt (-3/5) (4/5)]
def strong : I → Bloch :=
  ![pt 0 (-1), pt 0 (-1), pt (3/5) (4/5), pt (-3/5) (4/5)]
def edge : I → ℝ := ![1/2,1/2,0,0]
def full : I → ℝ := ![2/9,2/9,5/18,5/18]

theorem weak_tight : Tight equal weak 0 := by
  intro i
  rw [sub_zero]
  fin_cases i <;> norm_num [weak,equal] <;>
    nlinarith [pt_sq 1 0,pt_sq (-1) 0,pt_sq (3/5) (4/5),pt_sq (-3/5) (4/5),
      norm_nonneg (pt 1 0),norm_nonneg (pt (-1) 0),norm_nonneg (pt (3/5) (4/5)),
      norm_nonneg (pt (-3/5) (4/5))]

theorem strong_tight : Tight equal strong 0 := by
  intro i
  rw [sub_zero]
  fin_cases i <;> norm_num [strong,equal] <;>
    nlinarith [pt_sq 0 (-1),pt_sq (3/5) (4/5),pt_sq (-3/5) (4/5),
      norm_nonneg (pt 0 (-1)),norm_nonneg (pt (3/5) (4/5)), norm_nonneg (pt (-3/5) (4/5))]

theorem weak_contact : Contact equal weak 0 edge := by
  refine ⟨⟨?_,?_⟩,?_,fun i => (weak_tight i).le,fun i _ => weak_tight i⟩
  · intro i; fin_cases i <;> norm_num [edge]
  · norm_num [edge,Fin.sum_univ_four]
  · simp [edge,weak,mean,Fin.sum_univ_four,pt]
    module

theorem strong_contact : Contact equal strong 0 full := by
  refine ⟨⟨?_,?_⟩,?_,fun i => (strong_tight i).le,fun i _ => strong_tight i⟩
  · intro i; fin_cases i <;> norm_num [full]
  · norm_num [full,Fin.sum_univ_four]
  · simp [full,strong,mean,Fin.sum_univ_four,pt]
    module

theorem weak_unbalanced : ∑ i, ray equal weak 0 i ≠ 0 := by
  have e : ∑ i, ray equal weak 0 i = pt 0 (32/5) := by
    simp [ray,equal,weak,Fin.sum_univ_four,pt]
    module
  rw [e]
  intro z
  have h := pt_sq 0 (32/5)
  rw [z,norm_zero] at h
  norm_num at h

theorem strong_unbalanced : ∑ i, ray equal strong 0 i ≠ 0 := by
  have e : ∑ i, ray equal strong 0 i = pt 0 (-8/5) := by
    simp [ray,equal,strong,Fin.sum_univ_four,pt]
    module
  rw [e]
  intro z
  have h := pt_sq 0 (-8/5)
  rw [z,norm_zero] at h
  norm_num at h

end JointReadout
