import Recurrence

namespace GraphBell
noncomputable section

def P (z : ℝ) := z^8-z^7-2*z^6-z^5-5*z^4-5*z^3+3*z+1

theorem polyCont : Continuous P := by
  unfold P
  fun_prop

def rate : ℝ := 119/100

theorem negative : ∃ z : ℝ, -2 < z ∧ z < -rate ∧ P z = 0 := by
  obtain ⟨z,⟨hl,hu⟩,hz⟩ := intermediate_value_Ioo' (show (-2:ℝ) ≤ -rate by norm_num [rate])
    polyCont.continuousOn (show (0:ℝ) ∈ Set.Ioo (P (-rate)) (P (-2)) by
      constructor <;> norm_num [P,rate])
  exact ⟨z,hl,hu,hz⟩

theorem positiveRoot : ∃ z : ℝ, 2 < z ∧ z < 3 ∧ P z = 0 := by
  obtain ⟨z,⟨hl,hu⟩,hz⟩ := intermediate_value_Ioo (show (2:ℝ) ≤ 3 by norm_num)
    polyCont.continuousOn (show (0:ℝ) ∈ Set.Ioo (P 2) (P 3) by
      constructor <;> norm_num [P])
  exact ⟨z,hl,hu,hz⟩

theorem separated (r : ℝ) : ∃ z, P z = 0 ∧ rate ≤ |z| ∧ |z| ≤ 3 ∧ 1 + |r| ≤ |z-r| := by
  by_cases hr : 0 ≤ r
  · obtain ⟨z,hl,hu,hz⟩ := negative
    refine ⟨z,hz,?_⟩
    unfold rate at *
    rw [abs_of_nonpos (show z ≤ 0 by linarith),abs_of_nonneg hr,
      abs_of_nonpos (show z - r ≤ 0 by linarith)]
    exact ⟨by linarith,by linarith,by linarith⟩
  · obtain ⟨z,hl,hu,hz⟩ := positiveRoot
    refine ⟨z,hz,?_⟩
    unfold rate
    rw [abs_of_nonneg (show 0 ≤ z by linarith),abs_of_nonpos (show r ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ z - r by linarith)]
    exact ⟨by linarith,by linarith,by linarith⟩

end
end GraphBell
