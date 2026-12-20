import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

open Finset
namespace PartialSums

def digit (b n j : ℕ) := n / b^j % b

def Allowed (b p n : ℕ) := ∀ j, digit b n j < p

def read (b t n : ℕ) := Nat.ofDigits t (Nat.digits b n)

@[simp] theorem atZero (b j : ℕ) : digit b 0 j = 0 := by simp [digit]

@[simp] theorem units (b n : ℕ) : digit b n 0 = n % b := by simp [digit]

theorem tail (b n j : ℕ) : digit b n (j+1) = digit b (n / b) j := by
  simp [digit,Nat.div_div_eq_div_mul,pow_succ']

theorem low {b n : ℕ} (h : n < b) (j : ℕ) : digit b n (j+1) = 0 := by
  rw [tail,Nat.div_eq_of_lt h,atZero]

theorem validLow {b p n : ℕ} (h : n < b) (hn : n < p) : Allowed b p n := by
  rintro (_|j)
  · rwa [units,Nat.mod_eq_of_lt h]
  · rw [low h]
    omega

theorem monotoneBase {b p n : ℕ} (h : b ≤ p) (hb : 0 < b) : Allowed b p n :=
  fun _ => lt_of_lt_of_le (Nat.mod_lt _ hb) h

theorem shift {b p n : ℕ} (h : Allowed b p n) : Allowed b p (n/b) := by
  intro j
  rw [← tail]
  exact h _

@[simp] theorem read_zero (b t : ℕ) : read b t 0 = 0 := by simp [read]

@[simp] theorem read_self (b n : ℕ) : read b b n = n := Nat.ofDigits_digits _ _

theorem readStep {b : ℕ} (hb : 2 ≤ b) (t n : ℕ) :
    read b t n = n % b + t * read b t (n/b) := by
  by_cases hn : n = 0
  · simp [hn]
  · unfold read
    rw [Nat.digits_of_two_le_of_pos hb (Nat.pos_of_ne_zero hn),Nat.ofDigits_cons]

theorem readSmall {b n : ℕ} (hb : 2 ≤ b) (hn : n < b) (t : ℕ) :
    read b t n = n := by rw [readStep hb,Nat.mod_eq_of_lt hn,Nat.div_eq_of_lt hn]; simp

theorem readMul {b : ℕ} (hb : 2 ≤ b) (n t : ℕ) : read b t (b*n) = t*read b t n := by
  rw [readStep hb,Nat.mul_div_cancel_left _ (by omega : 0 < b)]
  simp

theorem read_inj {b t x y : ℕ} (hb : 2 ≤ b) (ht : 2 ≤ t)
    (hx : Allowed b t x) (hy : Allowed b t y) (h : read b t x = read b t y) : x = y := by
  by_cases h0 : x = 0 ∧ y = 0
  · omega
  have hx' : x % b < t := by simpa using hx 0
  have hy' : y % b < t := by simpa using hy 0
  rw [readStep hb _ x,readStep hb _ y] at h
  have l := congrArg (· % t) h
  have u := congrArg (· / t) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] at l
  simp only [Nat.add_mul_div_left _ _ (by omega : 0 < t),Nat.div_eq_of_lt hx',
    Nat.div_eq_of_lt hy',zero_add] at u
  have e := read_inj hb ht (shift hx) (shift hy) u
  exact (Nat.mod_add_div x b).symm.trans (by rw [l,e,Nat.mod_add_div])
termination_by x + y
decreasing_by
  have hi := Nat.div_le_self x b
  have hj := Nat.div_le_self y b
  by_cases he : x = 0
  · have := Nat.div_lt_self (by omega : 0 < y) hb
    omega
  · have := Nat.div_lt_self (by omega : 0 < x) hb
    omega

end PartialSums
