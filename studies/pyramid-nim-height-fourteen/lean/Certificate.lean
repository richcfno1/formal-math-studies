import Parallel
import Data

namespace Pyramid
noncomputable section

def rem : Nat → Nat
  | 0 => valid 28 14
  | g+1 => rem g ^^^ color g

def Check (g : Nat) : Prop :=
  color g = rem g ^^^ (rem g &&& pre 28 (color g))

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Split the two sweeps so that one kernel reduction never needs both caches.
theorem assemble (g a : Nat) (hr : (loop 28 (color g) true (28-1)).2 = a)
    (hf : color g = rem g ^^^ (rem g &&& (a ||| (loop 28 (color g) false (28-1)).2))) :
    Check g := by
  unfold Check pre
  rw [hr]
  exact hf

theorem reverseCheck0 : (loop 28 (color 0) true (28-1)).2 = reverse0 := by
  decide +kernel

theorem forwardCheck0 :
    color 0 = rem 0 ^^^ (rem 0 &&& (reverse0 ||| (loop 28 (color 0) false (28-1)).2)) := by
  decide +kernel

theorem checked0 : Check 0 :=
  assemble 0 reverse0 reverseCheck0 forwardCheck0

theorem reverseCheck1 : (loop 28 (color 1) true (28-1)).2 = reverse1 := by
  decide +kernel

theorem forwardCheck1 :
    color 1 = rem 1 ^^^ (rem 1 &&& (reverse1 ||| (loop 28 (color 1) false (28-1)).2)) := by
  decide +kernel

theorem checked1 : Check 1 :=
  assemble 1 reverse1 reverseCheck1 forwardCheck1

theorem reverseCheck2 : (loop 28 (color 2) true (28-1)).2 = reverse2 := by
  decide +kernel

theorem forwardCheck2 :
    color 2 = rem 2 ^^^ (rem 2 &&& (reverse2 ||| (loop 28 (color 2) false (28-1)).2)) := by
  decide +kernel

theorem checked2 : Check 2 :=
  assemble 2 reverse2 reverseCheck2 forwardCheck2

theorem reverseCheck3 : (loop 28 (color 3) true (28-1)).2 = reverse3 := by
  decide +kernel

theorem forwardCheck3 :
    color 3 = rem 3 ^^^ (rem 3 &&& (reverse3 ||| (loop 28 (color 3) false (28-1)).2)) := by
  decide +kernel

theorem checked3 : Check 3 :=
  assemble 3 reverse3 reverseCheck3 forwardCheck3

theorem reverseCheck4 : (loop 28 (color 4) true (28-1)).2 = reverse4 := by
  decide +kernel

theorem forwardCheck4 :
    color 4 = rem 4 ^^^ (rem 4 &&& (reverse4 ||| (loop 28 (color 4) false (28-1)).2)) := by
  decide +kernel

theorem checked4 : Check 4 :=
  assemble 4 reverse4 reverseCheck4 forwardCheck4

theorem reverseCheck5 : (loop 28 (color 5) true (28-1)).2 = reverse5 := by
  decide +kernel

theorem forwardCheck5 :
    color 5 = rem 5 ^^^ (rem 5 &&& (reverse5 ||| (loop 28 (color 5) false (28-1)).2)) := by
  decide +kernel

theorem checked5 : Check 5 :=
  assemble 5 reverse5 reverseCheck5 forwardCheck5

theorem reverseCheck6 : (loop 28 (color 6) true (28-1)).2 = reverse6 := by
  decide +kernel

theorem forwardCheck6 :
    color 6 = rem 6 ^^^ (rem 6 &&& (reverse6 ||| (loop 28 (color 6) false (28-1)).2)) := by
  decide +kernel

theorem checked6 : Check 6 :=
  assemble 6 reverse6 reverseCheck6 forwardCheck6

theorem reverseCheck7 : (loop 28 (color 7) true (28-1)).2 = reverse7 := by
  decide +kernel

theorem forwardCheck7 :
    color 7 = rem 7 ^^^ (rem 7 &&& (reverse7 ||| (loop 28 (color 7) false (28-1)).2)) := by
  decide +kernel

theorem checked7 : Check 7 :=
  assemble 7 reverse7 reverseCheck7 forwardCheck7

theorem reverseCheck8 : (loop 28 (color 8) true (28-1)).2 = reverse8 := by
  decide +kernel

theorem forwardCheck8 :
    color 8 = rem 8 ^^^ (rem 8 &&& (reverse8 ||| (loop 28 (color 8) false (28-1)).2)) := by
  decide +kernel

theorem checked8 : Check 8 :=
  assemble 8 reverse8 reverseCheck8 forwardCheck8

theorem reverseCheck9 : (loop 28 (color 9) true (28-1)).2 = reverse9 := by
  decide +kernel

theorem forwardCheck9 :
    color 9 = rem 9 ^^^ (rem 9 &&& (reverse9 ||| (loop 28 (color 9) false (28-1)).2)) := by
  decide +kernel

theorem checked9 : Check 9 :=
  assemble 9 reverse9 reverseCheck9 forwardCheck9

theorem reverseCheck10 : (loop 28 (color 10) true (28-1)).2 = reverse10 := by
  decide +kernel

theorem forwardCheck10 :
    color 10 = rem 10 ^^^ (rem 10 &&& (reverse10 ||| (loop 28 (color 10) false (28-1)).2)) := by
  decide +kernel

theorem checked10 : Check 10 :=
  assemble 10 reverse10 reverseCheck10 forwardCheck10

theorem classified : ∀ g : Fin 11, Check g.val := by
  intro ⟨g,h⟩
  show Check g
  cases g
  · exact checked0
  rename_i g
  cases g
  · exact checked1
  rename_i g
  cases g
  · exact checked2
  rename_i g
  cases g
  · exact checked3
  rename_i g
  cases g
  · exact checked4
  rename_i g
  cases g
  · exact checked5
  rename_i g
  cases g
  · exact checked6
  rename_i g
  cases g
  · exact checked7
  rename_i g
  cases g
  · exact checked8
  rename_i g
  cases g
  · exact checked9
  rename_i g
  cases g
  · exact checked10
  rename_i g
  omega

theorem witnessBits : (color 10).testBit 268410880 := by decide +kernel

theorem otherBits : (color 10).testBit 268390400 := by decide +kernel

end
end Pyramid
