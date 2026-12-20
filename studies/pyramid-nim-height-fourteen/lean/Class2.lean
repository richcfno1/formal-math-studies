import Stages

namespace Pyramid
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g2d0a : Nat × Nat := maskHint% 2 0 9
def g2d0b : Nat × Nat := maskHint% 2 0 18
def g2d0z : Nat := maskHint% 2 0 27

theorem g2d0first : loop 28 (color 2) false 9 = g2d0a := by
  decide +kernel

theorem g2d0next : portion (color 2) false 9 g2d0a 9 = g2d0b := by
  decide +kernel

theorem g2d0last : (portion (color 2) false 18 g2d0b 9).2 = g2d0z := by
  decide +kernel

theorem g2d0sweep : (loop 28 (color 2) false 27).2 = g2d0z :=
  completeSweep (color 2) false g2d0a g2d0b g2d0z
    g2d0first g2d0next g2d0last

def g2d1a : Nat × Nat := maskHint% 2 1 9
def g2d1b : Nat × Nat := maskHint% 2 1 18
def g2d1z : Nat := maskHint% 2 1 27

theorem g2d1first : loop 28 (color 2) true 9 = g2d1a := by
  decide +kernel

theorem g2d1next : portion (color 2) true 9 g2d1a 9 = g2d1b := by
  decide +kernel

theorem g2d1last : (portion (color 2) true 18 g2d1b 9).2 = g2d1z := by
  decide +kernel

theorem g2d1sweep : (loop 28 (color 2) true 27).2 = g2d1z :=
  completeSweep (color 2) true g2d1a g2d1b g2d1z
    g2d1first g2d1next g2d1last

theorem class2 : color 2 = rem 2 ^^^ (rem 2 &&& (g2d1z ||| g2d0z)) := by
  decide +kernel

theorem checked2 : Check 2 :=
  assemble 2 g2d1z g2d0z g2d1sweep g2d0sweep class2

end
end Pyramid
