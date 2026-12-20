import Five.E45.Code

namespace Five.E45
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

theorem valid20 : c.validPair 2 0 = true := by decide +kernel
theorem found20 : ∀ a, c.testMarker a 2 0 = true := by
  apply casesSix <;> decide +kernel

theorem valid21 : c.validPair 2 1 = true := by decide +kernel
theorem found21 : ∀ a, c.testMarker a 2 1 = true := by
  apply casesSix <;> decide +kernel

theorem valid23 : c.validPair 2 3 = true := by decide +kernel
theorem found23 : ∀ a, c.testMarker a 2 3 = true := by
  apply casesSix <;> decide +kernel

theorem valid24 : c.validPair 2 4 = true := by decide +kernel
theorem found24 : ∀ a, c.testMarker a 2 4 = true := by
  apply casesSix <;> decide +kernel

theorem valid25 : c.validPair 2 5 = true := by decide +kernel
theorem found25 : ∀ a, c.testMarker a 2 5 = true := by
  apply casesSix <;> decide +kernel

end Five.E45
