import Circular.Small2

/-!
# Short periods at a binary join

The neighbourhood consists of the last 61 body letters, the bridge of length
9, and the first 61 body letters, packed from low to high bits.  For a fixed
period p, bit i of the difference mask is set exactly when letters i and i+p
differ.  Spread each such bit to the left by up to ⌊4p/3⌋ positions, and test
that all 70 starting positions before the new body have been covered.
-/
namespace Intermediate.Binary

def bit (x i : Nat) : Fin 2 := if x.testBit i then 1 else 0

private theorem bit_inj {x i j : Nat} (h : bit x i = bit x j) :
    x.testBit i = x.testBit j := by
  unfold bit at h
  cases a : x.testBit i <;> cases b : x.testBit j <;> simp_all

private def spread (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => spread x n ||| (x >>> (n+1))

private theorem spread_sound {x i n : Nat} (he : ∀ j, j ≤ n → x.testBit (i+j) = false) :
    (spread x n).testBit i = false := by
  induction n with
  | zero => exact he 0 (by decide)
  | succ n ih =>
    rw [spread,Nat.testBit_or,ih (fun j hj => he j (by omega)),Nat.testBit_shiftRight,
      Nat.add_comm _ i,he _ (by omega)]
    rfl

def scan (x : Nat) : Nat → Bool
  | 0 => true
  | p+1 => ((spread (x ^^^ (x >>> (p+1))) (4*(p+1)/3)) % 2^70 == 2^70-1) && scan x p

private theorem scan_mask {x p n : Nat} (good : scan x n = true) (hp : 0 < p) (hn : p ≤ n) :
    (spread (x ^^^ (x >>> p)) (4*p/3)) % 2^70 = 2^70-1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true,beq_iff_eq] at good
    rcases Nat.eq_or_lt_of_le hn with rfl|lt
    · exact good.1
    · exact ih good.2 (by omega)

theorem scan_sound {x p i : Nat} (good : scan x 26 = true) (hp : 0 < p) (hn : p ≤ 26)
    (hi : i < 70) (match' : ∀ j, j ≤ 4*p/3 → bit x (i+j) = bit x (i+p+j)) : False := by
  have test := congrArg (fun y : Nat => y.testBit i) (scan_mask good hp hn)
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true hi,
    Bool.true_and] at test
  suffices (spread (x ^^^ (x >>> p)) (4*p/3)).testBit i = false by simp_all
  apply spread_sound
  intro j hj
  rw [Nat.testBit_xor,Nat.testBit_shiftRight,show p+(i+j)=i+p+j by omega,
    bit_inj (match' j hj),Bool.xor_self]

structure Join where
  a : Nat
  s : Nat
  b : Fin 2
  c : Nat
  deriving Inhabited

/-- Thue–Morse blocks of length 256. Their values are certified by `tile_correct`. -/
def tile (b : Fin 2) : Nat :=
  if b = 0 then 0x6996966996696996966969966996966996696996699696696996966996696996
  else 0x9669699669969669699696699669699669969669966969969669699669969669

def window (z : Join) : Nat :=
  (((tile z.b >>> (z.s-61)) % 2^61) ||| ((z.c % 2^9) <<< 61)) |||
    ((tile 0 >>> z.a) <<< 70)

theorem window_end (z : Join) (j : Nat) (hj : j < 61) :
    bit (window z) j = bit (tile z.b) (z.s-61+j) := by
  unfold bit window
  simp only [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,decide_eq_true hj,decide_eq_false (show ¬j≥61 by omega),
    decide_eq_false (show ¬j≥70 by omega)]
  simp

theorem window_bridge (z : Join) (j : Nat) (hj : j < 9) :
    bit (window z) (61+j) = bit z.c j := by
  unfold bit window
  simp only [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    show 61+j-61 = j by omega,decide_eq_true hj,
    decide_eq_false (show ¬61+j<61 by omega),decide_eq_true (show 61+j≥61 by omega),
    decide_eq_false (show ¬61+j≥70 by omega)]
  simp

theorem window_start (z : Join) (j : Nat) :
    bit (window z) (70+j) = bit (tile 0) (z.a+j) := by
  unfold bit window
  simp only [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,show 70+j-70 = j by omega,
    decide_eq_false (show ¬70+j<61 by omega),decide_eq_false (show ¬70+j-61<9 by omega),
    decide_eq_true (show 70+j≥70 by omega)]
  simp

end Intermediate.Binary
