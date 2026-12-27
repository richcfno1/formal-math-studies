import ChainRule
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

noncomputable section
namespace Fusion
variable {ι : Type*}

namespace Example

def unitMass : Mass (Fin 3) := ⟨fun _ => 1,fun _ => zero_lt_one⟩
def arc (b : Fin 3) : Graph (Fin 3) where
  w i j := if i = 0 ∧ j = b then 1 else 0
  pos _ _ := by split <;> norm_num

def complete : Graph (Fin 3) := ⟨fun _ _ => 1,fun _ _ => zero_le_one⟩

theorem unsafe_order : ¬exactPair unitMass (arc 1) (arc 2) := by
  intro h
  have hn := (pair_iff _ _ _).mp h 1 0 (by norm_num [edge,arc])
  norm_num [margin,Fin.sum_univ_three,term,unitMass,arc,below,above] at hn

theorem last_safe : safe unitMass (arc 2) complete := by
  intro i j _
  apply Finset.sum_nonneg
  intro k _
  unfold term
  split
  · norm_num [unitMass,complete]
  split
  · norm_num [unitMass,complete]
  norm_num [below,above,unitMass,complete]

theorem first_safe : safe unitMass (arc 1) (arc 2 + complete) := by
  have h (i j) : (arc 2 + complete).w i j = (arc 2).w i j + 1 := rfl
  intro i j he
  fin_cases i <;> fin_cases j <;>
    norm_num [edge,arc] at he
  all_goals simp only [margin,Fin.sum_univ_three,term,below,above,h]
  all_goals norm_num [unitMass,arc]

theorem masked :
    exactRun unitMass [arc 1,arc 2,complete] ∧
    ¬ robust unitMass [arc 1,arc 2,complete] := by
  refine ⟨(three ..).mpr ⟨first_safe,last_safe⟩,fun h => unsafe_order ?_⟩
  exact (pair_iff _ _ _).mpr ((List.pairwise_cons.mp ((uniform _ _).mp h)).1 _ (by simp))

end Example

end Fusion
