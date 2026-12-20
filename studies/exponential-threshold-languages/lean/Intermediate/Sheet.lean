import Intermediate.Compression

/-!
Each bit of a mask represents a starting position. Sheets concatenate
unrelated test strings. Only the indicated intervals of starting positions
are used. At an arbitrary offset inside a sheet the planes are projections
of the true letter stream, regardless of the names assigned to its states.
-/

namespace Variable
open Uniform

structure Sheet where
  bits : Nat
  len : Nat
  mask : Nat
  ps : List Plane

def Sheet.valid (z : Sheet) (a d e stop : Nat) : Bool :=
  (z.ps.all fun b => b.valid a z.bits z.len) &&
  (List.range stop).all fun p => p == 0 ||
    (spread (diff p z.ps) (e*p/d) 12 &&& z.mask) == z.mask

def trim (b : Plane) (r : Nat) : Plane := ⟨b.visible >>> r, b.hidden >>> r⟩

theorem trim_valid {b : Plane} {a r bits len : Nat} (ok : b.valid a bits len = true) :
    (trim b r).valid a (bits >>> r) (len-r) = true := by
  unfold Plane.valid
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,bit_low,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftRight,
    trim,Nat.zero_testBit]
  by_cases hi : i < len-r
  · have h := b.next ok (r+i) (by omega)
    rw [Nat.add_comm a i,← Nat.add_assoc,Nat.add_comm 1 i,← Nat.add_assoc,h.1,h.2]
    cases (bits.testBit (r+i)) <;> cases b.visible.testBit (r+i) <;>
      cases b.hidden.testBit (r+i) <;> simp
  · simp [hi]

private theorem no_diff {ps : List Plane} {p i : Nat}
    (eq : ∀ z ∈ ps, z.visible.testBit i = z.visible.testBit (i+p)) :
    (diff p ps).testBit i = false := by
  induction ps with
  | nil => simp [diff]
  | cons z rest ih =>
    have hz := eq z (by simp)
    rw [diff, Nat.testBit_or, ih (fun x hx => eq x (by simp [hx])),
      Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm p i, ← hz]
    simp

private theorem no_spread {d : Nat} (i k fuel : Nat)
    (zero : ∀ j, j ≤ k → d.testBit (i+j) = false) :
    (spread d k fuel).testBit i = false := by
  induction fuel generalizing i k with
  | zero => exact zero 0 (by omega)
  | succ f ih =>
    rw [spread]
    split
    · exact zero 0 (by omega)
    rw [Nat.testBit_or, Nat.testBit_shiftRight, ih i _ (fun j hj => zero j (by omega)),
      ih (k-k/2+i) _ (fun j hj => by
        rw [show k-k/2+i+j = i+(k-k/2+j) by omega]
        exact zero _ (by omega))]
    rfl

/-- Shift the sheet down to its selected segment. Padding beyond the
segment must never be read, so the validation is explicitly truncated. -/
theorem trim_partial {b : Plane} {a r bits len size : Nat} (fit : r+size ≤ len)
    (ok : b.valid a bits len = true) :
    (trim b r).valid a (bits >>> r) size = true := by
  have h := trim_valid (r:=r) ok
  unfold Plane.valid at h ⊢
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  have test := congrArg (fun z : Nat => z.testBit i) (beq_iff_eq.mp h)
  by_cases hi : i < size
  · simpa only [Nat.testBit_and,bit_low,decide_eq_true hi,
      decide_eq_true (show i < len-r by omega)] using test
  · simp [Nat.testBit_and,bit_low,hi]

theorem Sheet.safe {a d e bitsB size b r stop : Nat} {z : Sheet}
    {u : Bits} {s : States} (ha : 0 < a) (test : z.valid a d e stop = true)
    (fit : r+size ≤ z.len) (ht : Tracks a u s)
    (hu : ∀ j, j < size → u (b+j) = (z.bits >>> r).testBit j)
    (p : Nat) (hp : 0 < p) (lt : p < stop) (cover : bitsB+p+e*p/d ≤ size)
    (active : z.mask.testBit (r+bitsB) = true) :
    ¬ Match (read s) (b+bitsB) p (e*p/d+1) := by
  intro hm
  simp only [valid, Bool.and_eq_true] at test
  have result := List.all_eq_true.mp test.2 p (List.mem_range.mpr lt)
  simp only [show (p == 0) = false by simp [Nat.ne_of_gt hp], Bool.false_or] at result
  have witness := congrArg (fun val : Nat => val.testBit (r+bitsB)) (beq_iff_eq.mp result)
  have hz : (spread (diff p z.ps) (e*p/d) 12).testBit (r+bitsB) = false := by
    apply no_spread
    intro j hj
    apply no_diff
    intro plane mem
    have ok := trim_partial fit (List.all_eq_true.mp test.1 plane mem)
    obtain ⟨paint,pr⟩ := Plane.project ha ok ht hu
    have e1 := pr (bitsB+j) (by omega)
    have e2 := pr (bitsB+j+p) (by omega)
    simp only [trim,Nat.testBit_shiftRight] at e1 e2
    rw [Nat.add_assoc r bitsB j, Nat.add_assoc r (bitsB+j) p, ← e1,← e2,
      show b+(bitsB+j) = b+bitsB+j by omega,show b+(bitsB+j+p) = b+bitsB+p+j by omega]
    exact congrArg paint (hm j (by omega))
  simp [Nat.testBit_and, active,hz] at witness

end Variable
