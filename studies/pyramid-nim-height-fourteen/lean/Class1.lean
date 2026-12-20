import Stages

namespace Pyramid
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g1d0a : Nat × Nat := maskHint% 1 0 9
def g1d0b : Nat × Nat := maskHint% 1 0 18
def g1d0z : Nat := maskHint% 1 0 27

theorem g1d0first : loop 28 (color 1) false 9 = g1d0a := by
  decide +kernel

theorem g1d0next : portion (color 1) false 9 g1d0a 9 = g1d0b := by
  decide +kernel

theorem g1d0last : (portion (color 1) false 18 g1d0b 9).2 = g1d0z := by
  decide +kernel

theorem g1d0sweep : (loop 28 (color 1) false 27).2 = g1d0z :=
  completeSweep (color 1) false g1d0a g1d0b g1d0z
    g1d0first g1d0next g1d0last

def g1d1a : Nat × Nat := maskHint% 1 1 9
def g1d1b : Nat × Nat := maskHint% 1 1 18
def g1d1z : Nat := maskHint% 1 1 27

theorem g1d1first : loop 28 (color 1) true 9 = g1d1a := by
  decide +kernel

theorem g1d1next : portion (color 1) true 9 g1d1a 9 = g1d1b := by
  decide +kernel

theorem g1d1last : (portion (color 1) true 18 g1d1b 9).2 = g1d1z := by
  decide +kernel

theorem g1d1sweep : (loop 28 (color 1) true 27).2 = g1d1z :=
  completeSweep (color 1) true g1d1a g1d1b g1d1z
    g1d1first g1d1next g1d1last

theorem class1 : color 1 = rem 1 ^^^ (rem 1 &&& (g1d1z ||| g1d0z)) := by
  decide +kernel

theorem checked1 : Check 1 :=
  assemble 1 g1d1z g1d0z g1d1sweep g1d0sweep class1

end
end Pyramid
