import Five.E46.Code

namespace Five.E46
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

theorem valid10 : c.validPair 1 0 = true := by decide +kernel
theorem found10 : ∀ a, c.testMarker a 1 0 = true := by
  apply casesSix <;> decide +kernel

theorem valid12 : c.validPair 1 2 = true := by decide +kernel
theorem found12 : ∀ a, c.testMarker a 1 2 = true := by
  apply casesSix <;> decide +kernel

theorem valid13 : c.validPair 1 3 = true := by decide +kernel
theorem found13 : ∀ a, c.testMarker a 1 3 = true := by
  apply casesSix <;> decide +kernel

theorem valid14 : c.validPair 1 4 = true := by decide +kernel
theorem found14 : ∀ a, c.testMarker a 1 4 = true := by
  apply casesSix <;> decide +kernel

theorem valid15 : c.validPair 1 5 = true := by decide +kernel
theorem found15 : ∀ a, c.testMarker a 1 5 = true := by
  apply casesSix <;> decide +kernel

end Five.E46
