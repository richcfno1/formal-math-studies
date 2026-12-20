import Stages

namespace Pyramid
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g7d0a : Nat × Nat := maskHint% 7 0 9
def g7d0b : Nat × Nat := maskHint% 7 0 18
def g7d0z : Nat := maskHint% 7 0 27

theorem g7d0first : loop 28 (color 7) false 9 = g7d0a := by
  decide +kernel

theorem g7d0next : portion (color 7) false 9 g7d0a 9 = g7d0b := by
  decide +kernel

theorem g7d0last : (portion (color 7) false 18 g7d0b 9).2 = g7d0z := by
  decide +kernel

theorem g7d0sweep : (loop 28 (color 7) false 27).2 = g7d0z :=
  completeSweep (color 7) false g7d0a g7d0b g7d0z
    g7d0first g7d0next g7d0last

def g7d1a : Nat × Nat := maskHint% 7 1 9
def g7d1b : Nat × Nat := maskHint% 7 1 18
def g7d1z : Nat := maskHint% 7 1 27

theorem g7d1first : loop 28 (color 7) true 9 = g7d1a := by
  decide +kernel

theorem g7d1next : portion (color 7) true 9 g7d1a 9 = g7d1b := by
  decide +kernel

theorem g7d1last : (portion (color 7) true 18 g7d1b 9).2 = g7d1z := by
  decide +kernel

theorem g7d1sweep : (loop 28 (color 7) true 27).2 = g7d1z :=
  completeSweep (color 7) true g7d1a g7d1b g7d1z
    g7d1first g7d1next g7d1last

theorem class7 : color 7 = rem 7 ^^^ (rem 7 &&& (g7d1z ||| g7d0z)) := by
  decide +kernel

theorem checked7 : Check 7 :=
  assemble 7 g7d1z g7d0z g7d1sweep g7d0sweep class7

end
end Pyramid
