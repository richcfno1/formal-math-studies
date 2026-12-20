import Products.Data

namespace Products.Data
open Finite

set_option maxHeartbeats 10000000
set_option maxRecDepth 4000

def smallPhase (v : Nat) := (0x1080162044b0200b9000099c00800000001201480c >>> (1*(v%165))) % 2

theorem smallSyn : syncCheck 8 8 4 2 small smallPhase = true := by decide +kernel

end Products.Data
