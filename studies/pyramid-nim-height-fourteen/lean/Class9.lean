import Stages

namespace Pyramid
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g9d0a : Nat × Nat := maskHint% 9 0 9
def g9d0b : Nat × Nat := maskHint% 9 0 18
def g9d0z : Nat := maskHint% 9 0 27

theorem g9d0first : loop 28 (color 9) false 9 = g9d0a := by
  decide +kernel

theorem g9d0next : portion (color 9) false 9 g9d0a 9 = g9d0b := by
  decide +kernel

theorem g9d0last : (portion (color 9) false 18 g9d0b 9).2 = g9d0z := by
  decide +kernel

theorem g9d0sweep : (loop 28 (color 9) false 27).2 = g9d0z :=
  completeSweep (color 9) false g9d0a g9d0b g9d0z
    g9d0first g9d0next g9d0last

def g9d1a : Nat × Nat := maskHint% 9 1 9
def g9d1b : Nat × Nat := maskHint% 9 1 18
def g9d1z : Nat := maskHint% 9 1 27

theorem g9d1first : loop 28 (color 9) true 9 = g9d1a := by
  decide +kernel

theorem g9d1next : portion (color 9) true 9 g9d1a 9 = g9d1b := by
  decide +kernel

theorem g9d1last : (portion (color 9) true 18 g9d1b 9).2 = g9d1z := by
  decide +kernel

theorem g9d1sweep : (loop 28 (color 9) true 27).2 = g9d1z :=
  completeSweep (color 9) true g9d1a g9d1b g9d1z
    g9d1first g9d1next g9d1last

theorem class9 : color 9 = rem 9 ^^^ (rem 9 &&& (g9d1z ||| g9d0z)) := by
  decide +kernel

theorem checked9 : Check 9 :=
  assemble 9 g9d1z g9d0z g9d1sweep g9d0sweep class9

end
end Pyramid
