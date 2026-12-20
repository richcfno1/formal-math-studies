import Masks
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

namespace Permutations

abbrev F := ZMod 127
abbrev Quad := F × F × F
abbrev Mask := Bits 7
abbrev Seed := F × Mask × Mask

local instance : Fact (Nat.Prime 127) := ⟨by decide⟩

def value (t : F) (x : Quad) : F := x.1*t^2 + x.2.1*t + x.2.2
def slope (t : F) (x : Quad) : F := 2*x.1*t + x.2.1

theorem reconstruct {t : F} {x y : Quad} (hm : value t x = value t y)
    (hd : slope t x = slope t y) (ha : x.1 = y.1) : x = y := by
  unfold slope at hd
  rw [ha] at hd
  have hb := add_left_cancel hd
  unfold value at hm
  rw [ha, hb] at hm
  exact Prod.ext ha (Prod.ext hb (add_left_cancel hm))

theorem slope_sum (s t : F) (x : Quad) :
    (s-t)*(slope s x + slope t x) = 2*(value s x - value t x) := by
  unfold slope value
  ring

theorem slope_diff (s t : F) (x : Quad) :
    slope s x - slope t x = (2*(s-t))*x.1 := by
  unfold slope
  ring

theorem two_sites {s t : F} (d : s ≠ t) {x y : Quad}
    (hs : value s x = value s y) (ht : value t x = value t y)
    (ls : (slope s x).val ≤ (slope s y).val) (lt : (slope t x).val ≤ (slope t y).val)
    (carry : ((slope s x).val + (slope t x).val) / 127 =
      ((slope s y).val + (slope t y).val) / 127) : x = y := by
  have hm : slope s x + slope t x = slope s y + slope t y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr d)
    rw [slope_sum, slope_sum, hs, ht]
  have rem := congrArg ZMod.val hm
  rw [ZMod.val_add, ZMod.val_add] at rem
  have es : slope s x = slope s y := ZMod.val_injective 127 (by omega)
  have et : slope t x = slope t y := ZMod.val_injective 127 (by omega)
  apply reconstruct hs es
  apply mul_left_cancel₀ (mul_ne_zero (show (2 : F) ≠ 0 by decide) (sub_ne_zero.mpr d))
  rw [← slope_diff, ← slope_diff, es, et]

def binary (x : F) : Mask := fun i => x.val.testBit i.val

theorem binary_inj : Function.Injective binary := by
  intro x y h
  apply ZMod.val_injective 127
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · exact congrFun h ⟨i,hi⟩
  have hp : 127 ≤ 2^i := le_trans (show 127 ≤ 2^7 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le hp),
      Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le hp)]

def ord (u : Mask) (x : F) : ℕ := rank u (binary x)

theorem ord_lt (u : Mask) (x : F) : ord u x < 128 := rank_lt u (binary x)

theorem ord_inj {u : Mask} {x y : F} (h : ord u x = ord u y) : x = y :=
  binary_inj (rank_inj h)

/-- Strictly increasing encoding of a lexicographic triple in base 128. -/
def key (z : Seed) (x : Quad) : ℕ :=
  16384 * ord z.2.1 (value z.1 x) + 128 * (slope z.1 x).val + ord z.2.2 x.1

theorem first_le {z : Seed} {x y : Quad} (h : key z x ≤ key z y) :
    ord z.2.1 (value z.1 x) ≤ ord z.2.1 (value z.1 y) := by
  have := ord_lt z.2.2 y.1
  have := ZMod.val_lt (slope z.1 y)
  unfold key at h
  omega

theorem second_le {z : Seed} {x y : Quad} (h : key z x ≤ key z y)
    (e : value z.1 x = value z.1 y) : (slope z.1 x).val ≤ (slope z.1 y).val := by
  have := ord_lt z.2.2 y.1
  unfold key at h
  rw [e] at h
  omega

theorem third_le {z : Seed} {x y : Quad} (h : key z x ≤ key z y)
    (e : value z.1 x = value z.1 y) (d : slope z.1 x = slope z.1 y) :
    ord z.2.2 x.1 ≤ ord z.2.2 y.1 := by
  unfold key at h
  rw [e, d] at h
  exact Nat.le_of_add_le_add_left h

theorem key_inj (z : Seed) : Function.Injective (key z) := by
  intro x y h
  have e := ord_inj (le_antisymm (first_le h.le) (first_le h.ge))
  have d := ZMod.val_injective 127
    (le_antisymm (second_le h.le e) (second_le h.ge e.symm))
  exact reconstruct e d (ord_inj (le_antisymm (third_le h.le e d)
      (third_le h.ge e.symm d.symm)))

end Permutations
