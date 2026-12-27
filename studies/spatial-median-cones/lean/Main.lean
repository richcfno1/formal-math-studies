import Parity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-! Concrete witnesses for all three dimension alternatives. -/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Spatial

theorem real_alone : Alone (1:ℝ) := by
  refine ⟨norm_one,fun v hv => ?_⟩
  have he := hv.2
  simp at he
  have hs := hv.1
  simp [he] at hs

theorem euclidean_plane :
    Plane (EuclideanSpace.single (0 : Fin 2) (1:ℝ)) (EuclideanSpace.single 1 1) := by
  refine ⟨by simp,⟨by simp,by simp [EuclideanSpace.inner_single_left,EuclideanSpace.single]⟩,?_⟩
  intro z hz
  have he := hz.2
  simp [EuclideanSpace.inner_single_left] at he
  apply unit_axial (by simp) hz.1
  rw [transverse,sub_eq_zero,EuclideanSpace.inner_single_left]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [EuclideanSpace.single,he]

theorem euclidean_frame :
    Frame (EuclideanSpace.single (0 : Fin 3) (1:ℝ)) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) := by
  simp [Frame,Side,EuclideanSpace.inner_single_left,EuclideanSpace.single]

/-- Three unit reports in a radius-three ball, free weight 12/5.
The proposed radius five is sharp in space and infeasible in the plane. -/
theorem gap_example :
    Reach (univ : Finset (Fin 3)) (fun _ => 1) (fun _ => 3/5) 5 (12/5)
      (EuclideanSpace.single (0 : Fin 3) (1:ℝ)) ∧
    ¬ Reach (univ : Finset (Fin 3)) (fun _ => 1) (fun _ => 3/5) 5 (12/5)
      (EuclideanSpace.single (0 : Fin 2) (1:ℝ)) := by
  rw [uniform_space euclidean_frame (by simp) (by norm_num) (by norm_num) (by norm_num),
    parity_threshold euclidean_plane _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Spatial
