import Five.E46.Code

namespace Five.E46
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

theorem valid01 : c.validPair 0 1 = true := by decide +kernel
theorem found01 : ∀ a, c.testMarker a 0 1 = true := by
  apply casesSix <;> decide +kernel

theorem valid02 : c.validPair 0 2 = true := by decide +kernel
theorem found02 : ∀ a, c.testMarker a 0 2 = true := by
  apply casesSix <;> decide +kernel

theorem valid03 : c.validPair 0 3 = true := by decide +kernel
theorem found03 : ∀ a, c.testMarker a 0 3 = true := by
  apply casesSix <;> decide +kernel

theorem valid04 : c.validPair 0 4 = true := by decide +kernel
theorem found04 : ∀ a, c.testMarker a 0 4 = true := by
  apply casesSix <;> decide +kernel

theorem valid05 : c.validPair 0 5 = true := by decide +kernel
theorem found05 : ∀ a, c.testMarker a 0 5 = true := by
  apply casesSix <;> decide +kernel

end Five.E46
