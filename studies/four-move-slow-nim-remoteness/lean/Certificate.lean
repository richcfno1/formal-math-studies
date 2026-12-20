import Engine

namespace Slow
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A single natural-number equality computed by the Lean kernel. -/
theorem bitmap : check box := by unfold check; decide +kernel

end Slow
