import Construct
import Corners

namespace Grid

theorem exponential (r : ℕ) (h : 1 ≤ r) :
    2^r ≤ 8 * count (4*r) := by
  have p := (labelled r).trans (orbit_bound _)
  rw [Nat.mul_comm]
  exact p.trans (Nat.mul_le_mul_left _ (eight (by omega)))

theorem exponent (k : ℕ) (h : 5 ≤ k) :
    3+(k-1) < 2^(k-2) := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [show k+1-2=k-2+1 by omega,pow_succ]
    omega

theorem eventual (k : ℕ) (h : 5 ≤ k) : 2^(k-1) < count (2^k) := by
  have E : 4*2^(k-2)=2^k := by
    have e := pow_add (2:ℕ) 2 (k-2)
    rw [show 2+(k-2)=k by omega] at e
    exact e.symm
  have H := exponential (2^(k-2)) (Nat.one_le_two_pow)
  rw [E] at H
  apply Nat.lt_of_mul_lt_mul_left (a:=8)
  apply lt_of_lt_of_le _ H
  have q := Nat.pow_lt_pow_right (a:=2) (by decide) (exponent k h)
  rw [pow_add] at q
  exact q

theorem first : 32 ≤ count 32 := by
  have h := exponential 8 (by decide)
  change 256 ≤ 8 * count 32 at h
  omega

def Conjecture71 : Prop := ∀ k : ℕ, 1 ≤ k → count (2^k)=2^(k-1)

theorem counterexample : ¬Conjecture71 := by
  intro h
  exact (eventual 5 (by decide)).ne' (h 5 (by decide))

end Grid
