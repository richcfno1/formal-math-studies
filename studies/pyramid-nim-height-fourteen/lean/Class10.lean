import Stages

namespace Pyramid
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g10d0a : Nat × Nat := maskHint% 10 0 9
def g10d0b : Nat × Nat := maskHint% 10 0 18
def g10d0z : Nat := maskHint% 10 0 27

theorem g10d0first : loop 28 (color 10) false 9 = g10d0a := by
  decide +kernel

theorem g10d0next : portion (color 10) false 9 g10d0a 9 = g10d0b := by
  decide +kernel

theorem g10d0last : (portion (color 10) false 18 g10d0b 9).2 = g10d0z := by
  decide +kernel

theorem g10d0sweep : (loop 28 (color 10) false 27).2 = g10d0z :=
  completeSweep (color 10) false g10d0a g10d0b g10d0z
    g10d0first g10d0next g10d0last

def g10d1a : Nat × Nat := maskHint% 10 1 9
def g10d1b : Nat × Nat := maskHint% 10 1 18
def g10d1z : Nat := maskHint% 10 1 27

theorem g10d1first : loop 28 (color 10) true 9 = g10d1a := by
  decide +kernel

theorem g10d1next : portion (color 10) true 9 g10d1a 9 = g10d1b := by
  decide +kernel

theorem g10d1last : (portion (color 10) true 18 g10d1b 9).2 = g10d1z := by
  decide +kernel

theorem g10d1sweep : (loop 28 (color 10) true 27).2 = g10d1z :=
  completeSweep (color 10) true g10d1a g10d1b g10d1z
    g10d1first g10d1next g10d1last

theorem class10 : color 10 = rem 10 ^^^ (rem 10 &&& (g10d1z ||| g10d0z)) := by
  decide +kernel

theorem checked10 : Check 10 :=
  assemble 10 g10d1z g10d0z g10d1sweep g10d0sweep class10

end
end Pyramid
