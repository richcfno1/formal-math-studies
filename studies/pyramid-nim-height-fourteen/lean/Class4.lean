import Stages

namespace Pyramid
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g4d0a : Nat × Nat := maskHint% 4 0 9
def g4d0b : Nat × Nat := maskHint% 4 0 18
def g4d0z : Nat := maskHint% 4 0 27

theorem g4d0first : loop 28 (color 4) false 9 = g4d0a := by
  decide +kernel

theorem g4d0next : portion (color 4) false 9 g4d0a 9 = g4d0b := by
  decide +kernel

theorem g4d0last : (portion (color 4) false 18 g4d0b 9).2 = g4d0z := by
  decide +kernel

theorem g4d0sweep : (loop 28 (color 4) false 27).2 = g4d0z :=
  completeSweep (color 4) false g4d0a g4d0b g4d0z
    g4d0first g4d0next g4d0last

def g4d1a : Nat × Nat := maskHint% 4 1 9
def g4d1b : Nat × Nat := maskHint% 4 1 18
def g4d1z : Nat := maskHint% 4 1 27

theorem g4d1first : loop 28 (color 4) true 9 = g4d1a := by
  decide +kernel

theorem g4d1next : portion (color 4) true 9 g4d1a 9 = g4d1b := by
  decide +kernel

theorem g4d1last : (portion (color 4) true 18 g4d1b 9).2 = g4d1z := by
  decide +kernel

theorem g4d1sweep : (loop 28 (color 4) true 27).2 = g4d1z :=
  completeSweep (color 4) true g4d1a g4d1b g4d1z
    g4d1first g4d1next g4d1last

theorem class4 : color 4 = rem 4 ^^^ (rem 4 &&& (g4d1z ||| g4d0z)) := by
  decide +kernel

theorem checked4 : Check 4 :=
  assemble 4 g4d1z g4d0z g4d1sweep g4d0sweep class4

end
end Pyramid
