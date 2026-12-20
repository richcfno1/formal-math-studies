import Stages

namespace Pyramid
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g6d0a : Nat × Nat := maskHint% 6 0 9
def g6d0b : Nat × Nat := maskHint% 6 0 18
def g6d0z : Nat := maskHint% 6 0 27

theorem g6d0first : loop 28 (color 6) false 9 = g6d0a := by
  decide +kernel

theorem g6d0next : portion (color 6) false 9 g6d0a 9 = g6d0b := by
  decide +kernel

theorem g6d0last : (portion (color 6) false 18 g6d0b 9).2 = g6d0z := by
  decide +kernel

theorem g6d0sweep : (loop 28 (color 6) false 27).2 = g6d0z :=
  completeSweep (color 6) false g6d0a g6d0b g6d0z
    g6d0first g6d0next g6d0last

def g6d1a : Nat × Nat := maskHint% 6 1 9
def g6d1b : Nat × Nat := maskHint% 6 1 18
def g6d1z : Nat := maskHint% 6 1 27

theorem g6d1first : loop 28 (color 6) true 9 = g6d1a := by
  decide +kernel

theorem g6d1next : portion (color 6) true 9 g6d1a 9 = g6d1b := by
  decide +kernel

theorem g6d1last : (portion (color 6) true 18 g6d1b 9).2 = g6d1z := by
  decide +kernel

theorem g6d1sweep : (loop 28 (color 6) true 27).2 = g6d1z :=
  completeSweep (color 6) true g6d1a g6d1b g6d1z
    g6d1first g6d1next g6d1last

theorem class6 : color 6 = rem 6 ^^^ (rem 6 &&& (g6d1z ||| g6d0z)) := by
  decide +kernel

theorem checked6 : Check 6 :=
  assemble 6 g6d1z g6d0z g6d1sweep g6d0sweep class6

end
end Pyramid
