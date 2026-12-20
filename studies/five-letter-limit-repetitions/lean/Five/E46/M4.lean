import Five.E46.Code

namespace Five.E46
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

theorem valid40 : c.validPair 4 0 = true := by decide +kernel
theorem found40 : ∀ a, c.testMarker a 4 0 = true := by
  apply casesSix <;> decide +kernel

theorem valid41 : c.validPair 4 1 = true := by decide +kernel
theorem found41 : ∀ a, c.testMarker a 4 1 = true := by
  apply casesSix <;> decide +kernel

theorem valid42 : c.validPair 4 2 = true := by decide +kernel
theorem found42 : ∀ a, c.testMarker a 4 2 = true := by
  apply casesSix <;> decide +kernel

theorem valid43 : c.validPair 4 3 = true := by decide +kernel
theorem found43 : ∀ a, c.testMarker a 4 3 = true := by
  apply casesSix <;> decide +kernel

theorem valid45 : c.validPair 4 5 = true := by decide +kernel
theorem found45 : ∀ a, c.testMarker a 4 5 = true := by
  apply casesSix <;> decide +kernel

end Five.E46
