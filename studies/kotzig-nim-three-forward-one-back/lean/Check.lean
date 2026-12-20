import Machine

namespace Backward

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

theorem checked000 : certificate false false false t000 n000 = true := by decide +kernel

theorem checked001 : certificate false false true t001 n001 = true := by decide +kernel

theorem checked010 : certificate false true false t010 n010 = true := by decide +kernel

theorem checked011 : certificate false true true t011 n011 = true := by decide +kernel

theorem checked100 : certificate true false false t100 n100 = true := by decide +kernel

theorem checked101 : certificate true false true t101 n101 = true := by decide +kernel

theorem checked110 : certificate true true false t110 n110 = true := by decide +kernel

theorem checked111 : certificate true true true t111 n111 = true := by decide +kernel

end Backward
