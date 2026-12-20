import Stages

namespace Pyramid
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g8d0a : Nat × Nat := maskHint% 8 0 9
def g8d0b : Nat × Nat := maskHint% 8 0 18
def g8d0z : Nat := maskHint% 8 0 27

theorem g8d0first : loop 28 (color 8) false 9 = g8d0a := by
  decide +kernel

theorem g8d0next : portion (color 8) false 9 g8d0a 9 = g8d0b := by
  decide +kernel

theorem g8d0last : (portion (color 8) false 18 g8d0b 9).2 = g8d0z := by
  decide +kernel

theorem g8d0sweep : (loop 28 (color 8) false 27).2 = g8d0z :=
  completeSweep (color 8) false g8d0a g8d0b g8d0z
    g8d0first g8d0next g8d0last

def g8d1a : Nat × Nat := maskHint% 8 1 9
def g8d1b : Nat × Nat := maskHint% 8 1 18
def g8d1z : Nat := maskHint% 8 1 27

theorem g8d1first : loop 28 (color 8) true 9 = g8d1a := by
  decide +kernel

theorem g8d1next : portion (color 8) true 9 g8d1a 9 = g8d1b := by
  decide +kernel

theorem g8d1last : (portion (color 8) true 18 g8d1b 9).2 = g8d1z := by
  decide +kernel

theorem g8d1sweep : (loop 28 (color 8) true 27).2 = g8d1z :=
  completeSweep (color 8) true g8d1a g8d1b g8d1z
    g8d1first g8d1next g8d1last

theorem class8 : color 8 = rem 8 ^^^ (rem 8 &&& (g8d1z ||| g8d0z)) := by
  decide +kernel

theorem checked8 : Check 8 :=
  assemble 8 g8d1z g8d0z g8d1sweep g8d0sweep class8

end
end Pyramid
