import Five.E45.Code

namespace Five.E45
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

theorem valid50 : c.validPair 5 0 = true := by decide +kernel
theorem found50 : ∀ a, c.testMarker a 5 0 = true := by
  apply casesSix <;> decide +kernel

theorem valid51 : c.validPair 5 1 = true := by decide +kernel
theorem found51 : ∀ a, c.testMarker a 5 1 = true := by
  apply casesSix <;> decide +kernel

theorem valid52 : c.validPair 5 2 = true := by decide +kernel
theorem found52 : ∀ a, c.testMarker a 5 2 = true := by
  apply casesSix <;> decide +kernel

theorem valid53 : c.validPair 5 3 = true := by decide +kernel
theorem found53 : ∀ a, c.testMarker a 5 3 = true := by
  apply casesSix <;> decide +kernel

theorem valid54 : c.validPair 5 4 = true := by decide +kernel
theorem found54 : ∀ a, c.testMarker a 5 4 = true := by
  apply casesSix <;> decide +kernel

end Five.E45
