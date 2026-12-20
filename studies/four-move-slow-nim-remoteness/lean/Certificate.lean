import Engine
import Lean

namespace Slow
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- The elaborator supplies only numerals. Each segment between these guesses
-- is checked independently by kernel reduction below.
elab "bitmapValue%" d:num : term => do
  return Lean.mkRawNatLit (iteration box d.getNat)

def segment (t : Nat) : Nat → Nat
  | 0 => t
  | i+1 => fill (width box) ^^^
      (sweep (segment t i) box 1 4 &&& fill (width box))

theorem segment_spec (d i : Nat) :
    iteration box (d+i) = segment (iteration box d) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.add_succ, iteration, segment, ih]

theorem chain (d i t u : Nat) (h : iteration box d = t) (s : segment t i = u) :
    iteration box (d+i) = u := by
  rw [segment_spec, h, s]

theorem finish (x y : Nat) (hx : iteration box 17 = x) (hy : iteration box 19 = y)
    (h : (y ^^^ x) = 1 <<< (width box - 1)) : check box := by
  unfold check
  rw [hx, hy]
  exact h

def state0 := fill (width box)

theorem certified0 : iteration box 0 = state0 := rfl

noncomputable def state4 : Nat := bitmapValue% 4

theorem range4 : segment state0 4 = state4 := by decide +kernel

theorem certified4 : iteration box 4 = state4 :=
  chain 0 4 state0 state4 certified0 range4

noncomputable def state8 : Nat := bitmapValue% 8

theorem range8 : segment state4 4 = state8 := by decide +kernel

theorem certified8 : iteration box 8 = state8 :=
  chain 4 4 state4 state8 certified4 range8

noncomputable def state12 : Nat := bitmapValue% 12

theorem range12 : segment state8 4 = state12 := by decide +kernel

theorem certified12 : iteration box 12 = state12 :=
  chain 8 4 state8 state12 certified8 range12

noncomputable def state17 : Nat := bitmapValue% 17

theorem range17 : segment state12 5 = state17 := by decide +kernel

theorem certified17 : iteration box 17 = state17 :=
  chain 12 5 state12 state17 certified12 range17

noncomputable def state19 : Nat := bitmapValue% 19

theorem range19 : segment state17 2 = state19 := by decide +kernel

theorem certified19 : iteration box 19 = state19 :=
  chain 17 2 state17 state19 certified17 range19

theorem maskDifference : (state19 ^^^ state17) = 1 <<< (width box - 1) := by
  decide +kernel

theorem bitmap : check box :=
  finish state17 state19 certified17 certified19 maskDifference

end Slow
