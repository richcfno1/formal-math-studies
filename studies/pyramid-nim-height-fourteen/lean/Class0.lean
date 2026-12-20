import Stages

namespace Pyramid
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g0d0a : Nat × Nat := maskHint% 0 0 9
def g0d0b : Nat × Nat := maskHint% 0 0 18
def g0d0z : Nat := maskHint% 0 0 27

theorem g0d0first : loop 28 (color 0) false 9 = g0d0a := by
  decide +kernel

theorem g0d0next : portion (color 0) false 9 g0d0a 9 = g0d0b := by
  decide +kernel

theorem g0d0last : (portion (color 0) false 18 g0d0b 9).2 = g0d0z := by
  decide +kernel

theorem g0d0sweep : (loop 28 (color 0) false 27).2 = g0d0z :=
  completeSweep (color 0) false g0d0a g0d0b g0d0z
    g0d0first g0d0next g0d0last

def g0d1a : Nat × Nat := maskHint% 0 1 9
def g0d1b : Nat × Nat := maskHint% 0 1 18
def g0d1z : Nat := maskHint% 0 1 27

theorem g0d1first : loop 28 (color 0) true 9 = g0d1a := by
  decide +kernel

theorem g0d1next : portion (color 0) true 9 g0d1a 9 = g0d1b := by
  decide +kernel

theorem g0d1last : (portion (color 0) true 18 g0d1b 9).2 = g0d1z := by
  decide +kernel

theorem g0d1sweep : (loop 28 (color 0) true 27).2 = g0d1z :=
  completeSweep (color 0) true g0d1a g0d1b g0d1z
    g0d1first g0d1next g0d1last

theorem class0 : color 0 = rem 0 ^^^ (rem 0 &&& (g0d1z ||| g0d0z)) := by
  decide +kernel

theorem checked0 : Check 0 :=
  assemble 0 g0d1z g0d0z g0d1sweep g0d0sweep class0

end
end Pyramid
