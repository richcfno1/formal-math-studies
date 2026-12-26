import Faces
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! An optimal cell can have positive response beyond the separation scale. -/
namespace Monge

def demoA (i : Axis 1) : ℝ := if i.val = 0 then 2 else 3
def demoB (j : Axis 1) : ℝ := if j.val = 0 then 3 else 2
def demoCost : Grid 1 1 := encode (fun _ => 1)

theorem demo_balanced : Balanced demoA demoB := by
  refine ⟨fun i => ?_,fun j => ?_,?_⟩
  · unfold demoA
    split <;> norm_num
  · unfold demoB
    split <;> norm_num
  · norm_num [Axis,Fin.sum_univ_two,Fin.sum_univ_succ,demoA,demoB]

theorem demo_large : Admissible demoA demoB 2 := by
  refine ⟨by norm_num,fun i => ?_,fun j => ?_⟩
  · unfold demoA
    split <;> norm_num
  · unfold demoB
    split <;> norm_num

theorem demo_optimal : Optimal demoA demoB demoCost (north demoA demoB) := by
  apply north_optimal demo_balanced
  unfold IsMonge demoCost
  rw [bend_encode]
  exact fun _ => zero_le_one

theorem large_pin_misses :
    north demoA demoB 1 0 = 1 ∧
    signal demoA demoB 2 (bend demoCost) 1 0 = 1 ∧
    signal demoA demoB 1 (bend demoCost) 1 0 = 0 := by
  unfold demoCost
  rw [bend_encode]
  norm_num [north,upper,front,Axis,Fin.sum_univ_two,Fin.sum_univ_succ,demoA,demoB,signal,Cut,
    Fintype.sum_prod_type,Fin.sum_univ_one,ray,ramp,skew,levels]

end Monge
