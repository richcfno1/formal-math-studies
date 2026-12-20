import Stages

namespace Pyramid
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g3d0a : Nat × Nat := maskHint% 3 0 9
def g3d0b : Nat × Nat := maskHint% 3 0 18
def g3d0z : Nat := maskHint% 3 0 27

theorem g3d0first : loop 28 (color 3) false 9 = g3d0a := by
  decide +kernel

theorem g3d0next : portion (color 3) false 9 g3d0a 9 = g3d0b := by
  decide +kernel

theorem g3d0last : (portion (color 3) false 18 g3d0b 9).2 = g3d0z := by
  decide +kernel

theorem g3d0sweep : (loop 28 (color 3) false 27).2 = g3d0z :=
  completeSweep (color 3) false g3d0a g3d0b g3d0z
    g3d0first g3d0next g3d0last

def g3d1a : Nat × Nat := maskHint% 3 1 9
def g3d1b : Nat × Nat := maskHint% 3 1 18
def g3d1z : Nat := maskHint% 3 1 27

theorem g3d1first : loop 28 (color 3) true 9 = g3d1a := by
  decide +kernel

theorem g3d1next : portion (color 3) true 9 g3d1a 9 = g3d1b := by
  decide +kernel

theorem g3d1last : (portion (color 3) true 18 g3d1b 9).2 = g3d1z := by
  decide +kernel

theorem g3d1sweep : (loop 28 (color 3) true 27).2 = g3d1z :=
  completeSweep (color 3) true g3d1a g3d1b g3d1z
    g3d1first g3d1next g3d1last

theorem class3 : color 3 = rem 3 ^^^ (rem 3 &&& (g3d1z ||| g3d0z)) := by
  decide +kernel

theorem checked3 : Check 3 :=
  assemble 3 g3d1z g3d0z g3d1sweep g3d0sweep class3

end
end Pyramid
