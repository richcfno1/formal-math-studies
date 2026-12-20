import Intermediate.TernaryBasic

/-! Short matches and the finite base cases are checked using the same
parallel test. One bit represents one position. The mask made by spread
has a 1 only when a mismatch occurs at one of the required offsets. -/
namespace Ternary
def low (k : Nat) : Nat := (1 <<< k) - 1

theorem low_bit (k i : Nat) : (low k).testBit i = decide (i < k) := by
  rw [low,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

def merge (n x y : Nat) := (x &&& low n) ||| (y <<< n)

theorem merge_bit (n x y i : Nat) :
    (merge n x y).testBit i = if i < n then x.testBit i else y.testBit (i-n) := by
  rw [merge,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,low_bit]
  by_cases h : i < n
  · simp [h,show ¬ i ≥ n by omega]
  · simp [h,show i ≥ n by omega]

def spread (v k : Nat) : Nat → Nat
  | 0 => v
  | f+1 => if k = 0 then v else
    let b := spread v (k/2) f
    b ||| (b >>> (k - k/2))

theorem spread_false {v : Nat} (i k f : Nat) (h : ∀ j, j ≤ k → v.testBit (i+j) = false) :
    (spread v k f).testBit i = false := by
  induction f generalizing i k with
  | zero => exact h 0 (by omega)
  | succ f ih =>
    rw [spread]
    split
    · exact h 0 (by omega)
    rw [Nat.testBit_or,Nat.testBit_shiftRight,ih i _ (fun j hj => h j (by omega)),
        ih (k-k/2+i) _ (fun j hj => by
          rw [show k-k/2+i+j = i+(k-k/2+j) by omega]
          exact h _ (by omega))]
    rfl

def diff (x y p : Nat) := (x ^^^ (x >>> p)) ||| (y ^^^ (y >>> p))

def test (x y starts stop fuel : Nat) : Bool :=
  (List.range stop).all fun p =>
    p == 0 || ((spread (diff x y p) (3*p/4) fuel &&& low starts) == low starts)

theorem impossible {x y starts stop fuel i p : Nat} (good : test x y starts stop fuel = true)
    (hi : i < starts) (hp : 0 < p) (hlt : p < stop)
    (eq : ∀ j, j ≤ 3*p/4 → x.testBit (i+j) = x.testBit (i+p+j) ∧
      y.testBit (i+j) = y.testBit (i+p+j)) : False := by
  have a := List.all_eq_true.mp good p (List.mem_range.mpr hlt)
  simp only [show (p == 0) = false by simp [Nat.ne_of_gt hp],Bool.false_or] at a
  have b := congrArg (fun v : Nat => v.testBit i) (beq_iff_eq.mp a)
  have c : (spread (diff x y p) (3*p/4) fuel).testBit i = false := by
    apply spread_false
    intro j hj
    rw [diff,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_shiftRight,
        Nat.testBit_shiftRight,show p+(i+j) = i+p+j by omega,(eq _ hj).1,(eq _ hj).2]
    simp
  simp [Nat.testBit_and,low_bit,hi,c] at b

/-- The mask of a given letter, for the first n letters of a block. -/
def ink (b : Bool) (x v : L) : Nat → Nat
  | 0 => 0
  | n+1 => merge n (ink b x v n) (if glyph b x n = v then 1 else 0)

theorem ink_bit (b : Bool) (x v : L) (n j : Nat) (hj : j < n) :
    (ink b x v n).testBit j = decide (glyph b x j = v) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ink,merge_bit]
    split
    · exact ih (by omega)
    · rw [show j = n by omega,Nat.sub_self]
      by_cases h : glyph b x n = v <;> simp [h]

end Ternary
