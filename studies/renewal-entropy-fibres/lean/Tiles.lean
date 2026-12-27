import Precision

/-!
# Two return blocks with the same mass and first moment

Lengths are one-based in the display below. The common terminal
length 15 can be replaced by a translated normalized return system.

* `true` selects 2, 6, 8, 9, 11.
* `false` selects 3, 4, 6, 13, 14.
-/

open Finset
noncomputable section
namespace Renewal

def tile (e : Bool) (i : ℕ) : Bool :=
  if e then decide (i = 1 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 10)
  else decide (i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13)

def join (e : Bool) (a : Mask) : Mask :=
  fun i => if i < 15 then tile e i else a (i-15)

def intercept (q : ℝ) : ℝ := 9 - 18*q + 16*q^2 - 15*q^15

variable {q : ℝ}

theorem tile_mass (h : Plastic q) (e : Bool) (a : Mask) :
    (∑ i ∈ range 15, term q (join e a) 0 i) = 1 - q^15 := by
  cases e <;> norm_num [sum_range_succ, term, bit, join, tile]
  · linear_combination (1+q^2+q^5-q^6+q^7+q^10+q^12) * h.2
  · linear_combination (1+q^3+q^5+q^7+q^10-q^11+q^12) * h.2

theorem tile_first (h : Plastic q) (e : Bool) (a : Mask) :
    (∑ i ∈ range 15, term q (join e a) 1 i) = intercept q := by
  cases e <;> norm_num [sum_range_succ, term, bit, join, tile, intercept]
  · linear_combination (9-18*q+25*q^2-12*q^3+3*q^4+13*q^5-15*q^6+
      16*q^7-2*q^8+q^9+14*q^10-q^11+15*q^12) * h.2
  · linear_combination (9-18*q+23*q^2-9*q^3+5*q^4+14*q^5-10*q^6+
      19*q^7-4*q^8+15*q^10-15*q^11+15*q^12) * h.2

theorem join_bit (e : Bool) (a : Mask) (i : ℕ) :
    bit (join e a) (i+15) = bit a i := by simp [bit,join]

theorem join_mass (h : Plastic q) (e : Bool) (a : Mask) :
    moment q (join e a) 0 = 1 - q^15 + q^15 * moment q a 0 := by
  unfold moment
  rw [← (term_summable h (join e a) 0).sum_add_tsum_nat_add 15, tile_mass h,
    ← (term_summable h a 0).tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  simp only [term, join_bit, Nat.add_right_comm i 15 1, pow_add q (i+1) 15, pow_zero]
  ring

theorem join_normal (h : Plastic q) (e : Bool) {a : Mask} (ha : Normal q a) :
    Normal q (join e a) := by
  unfold Normal at *
  rw [join_mass h,ha,mul_one,sub_add_cancel]

theorem join_mean (h : Plastic q) (e : Bool) {a : Mask} (ha : Normal q a) :
    moment q (join e a) 1 = intercept q + q^15 * (moment q a 1 + 15) := by
  have hsplit := (term_summable h (join e a) 1).sum_add_tsum_nat_add 15
  rw [tile_first h] at hsplit
  have htail : (∑' i, term q (join e a) 1 (i+15)) =
      q^15 * (moment q a 1 + 15 * moment q a 0) := by
    unfold moment
    have h0 := (term_summable h a 0).mul_left 15
    rw [← (term_summable h a 0).tsum_mul_left, ← (term_summable h a 1).tsum_add h0,
      ← ((term_summable h a 1).add h0).tsum_mul_left]
    apply tsum_congr
    intro i
    simp only [term, join_bit, Nat.add_right_comm i 15 1, pow_add q (i+1) 15,
      pow_zero,pow_one,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    ring
  unfold Normal at ha
  rw [htail,ha,mul_one] at hsplit
  exact hsplit.symm

end Renewal
