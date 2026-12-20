import Stages

namespace Pyramid
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g5d0a : Nat × Nat := maskHint% 5 0 9
def g5d0b : Nat × Nat := maskHint% 5 0 18
def g5d0z : Nat := maskHint% 5 0 27

theorem g5d0first : loop 28 (color 5) false 9 = g5d0a := by
  decide +kernel

theorem g5d0next : portion (color 5) false 9 g5d0a 9 = g5d0b := by
  decide +kernel

theorem g5d0last : (portion (color 5) false 18 g5d0b 9).2 = g5d0z := by
  decide +kernel

theorem g5d0sweep : (loop 28 (color 5) false 27).2 = g5d0z :=
  completeSweep (color 5) false g5d0a g5d0b g5d0z
    g5d0first g5d0next g5d0last

def g5d1a : Nat × Nat := maskHint% 5 1 9
def g5d1b : Nat × Nat := maskHint% 5 1 18
def g5d1z : Nat := maskHint% 5 1 27

theorem g5d1first : loop 28 (color 5) true 9 = g5d1a := by
  decide +kernel

theorem g5d1next : portion (color 5) true 9 g5d1a 9 = g5d1b := by
  decide +kernel

theorem g5d1last : (portion (color 5) true 18 g5d1b 9).2 = g5d1z := by
  decide +kernel

theorem g5d1sweep : (loop 28 (color 5) true 27).2 = g5d1z :=
  completeSweep (color 5) true g5d1a g5d1b g5d1z
    g5d1first g5d1next g5d1last

theorem class5 : color 5 = rem 5 ^^^ (rem 5 &&& (g5d1z ||| g5d0z)) := by
  decide +kernel

theorem checked5 : Check 5 :=
  assemble 5 g5d1z g5d0z g5d1sweep g5d0sweep class5

end
end Pyramid
