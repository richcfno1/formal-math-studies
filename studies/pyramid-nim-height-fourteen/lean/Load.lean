import Lean

namespace Pyramid

/-- Elaborate candidate data directly as a natural numeral. -/
def unpack (s : ByteArray) (base : Nat) : Nat → Nat
  | 0 => Id.run do
    let mut v := 0
    for i in [0:128] do
      v := (v <<< 8) + s[base + (127-i)]!.toNat
    return v
  | k+1 =>
    let t := 128 <<< k
    unpack s base k ||| (unpack s (base+t) k <<< (8*t))

elab "literal%" i:num : term => do
  let some dir ← IO.getEnv "PYRAMID_MASK_DIR" | throwError "run the study verifier to prepare the masks"
  let b ← IO.FS.readBinFile (System.FilePath.mk dir / s!"cert{i.getNat}.bin")
  unless b.size = 2^25 do throwError "expected a mask of length 2^28"
  return Lean.mkRawNatLit (unpack b 0 18)

end Pyramid
