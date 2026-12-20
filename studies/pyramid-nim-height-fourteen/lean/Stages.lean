import Parallel
import Data

namespace Pyramid
noncomputable section

def rem : Nat → Nat
  | 0 => valid 28 14
  | g+1 => rem g ^^^ color g

def Check (g : Nat) : Prop :=
  color g = rem g ^^^ (rem g &&& pre 28 (color g))

def portion (t : Nat) (r : Bool) (m : Nat) (v : Nat × Nat) : Nat → Nat × Nat
  | 0 => v
  | j+1 =>
    let (f,z) := portion t r m v j
    let y := shift 28 (if r then 28-(m+j)-2 else m+j) (t ||| f)
    (y,z ||| y)

theorem portion_spec (t : Nat) (r : Bool) (m k : Nat) :
    loop 28 t r (m+k) = portion t r m (loop 28 t r m) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, loop, portion, ih]

theorem completeSweep (t : Nat) (r : Bool) (a b : Nat × Nat) (z : Nat)
    (ha : loop 28 t r 9 = a) (hb : portion t r 9 a 9 = b)
    (hz : (portion t r 18 b 9).2 = z) : (loop 28 t r 27).2 = z := by
  have h18 : loop 28 t r 18 = b := by
    rw [show 18 = 9+9 from rfl, portion_spec, ha, hb]
  rw [show 27 = 18+9 from rfl, portion_spec, h18, hz]

theorem assemble (g a b : Nat)
    (hr : (loop 28 (color g) true 27).2 = a)
    (hf : (loop 28 (color g) false 27).2 = b)
    (hc : color g = rem g ^^^ (rem g &&& (a ||| b))) : Check g := by
  unfold Check pre
  rw [show 28-1 = 27 from rfl, hr, hf]
  exact hc

end

open Lean in
/-- Produce candidate numerals only. No proof uses an evaluation oracle.
The kernel checks each interval from its predecessor. -/
elab "maskHint%" g:num r:num k:num : term => do
  let readPlane := fun (n : Name) => do
    let .defnInfo v ← getConstInfo n | throwError "expected a definition"
    let .lit (.natVal t) := v.value | throwError "expected a plane numeral"
    pure t
  let p₀ ← readPlane ``plane0
  let p₁ ← readPlane ``plane1
  let p₂ ← readPlane ``plane2
  let p₃ ← readPlane ``plane3
  let u := p₀ ||| p₁ ||| p₂ ||| p₃
  let bit := fun (p i : Nat) => if (g.getNat+1).testBit i then p else u ^^^ p
  let t := bit p₀ 0 &&& bit p₁ 1 &&& bit p₂ 2 &&& bit p₃ 3
  let (f,z) := loop 28 t (r.getNat == 1) k.getNat
  if k.getNat == 27 then return mkRawNatLit z
  return mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat)
    (mkRawNatLit f) (mkRawNatLit z)

end Pyramid
