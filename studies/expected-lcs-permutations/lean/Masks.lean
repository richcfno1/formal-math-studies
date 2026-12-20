import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Permutations

abbrev Bits (k : ℕ) := Fin k → Bool

def dropBit {k : ℕ} (x : Bits (k+1)) : Bits k := fun i => x i.succ

theorem same_bits {k : ℕ} {x y : Bits (k+1)} (h : dropBit x = dropBit y)
    (h₀ : x 0 = y 0) : x = y := by
  ext i
  cases i using Fin.cases with
  | zero => exact h₀
  | succ i => exact congrFun h i

def digit (u x : Bool) : ℕ := if x = u then 0 else 1

theorem digit_le (u x : Bool) : digit u x ≤ 1 := by unfold digit; split <;> decide

theorem digit_inj {u x y : Bool} (h : digit u x = digit u y) : x = y := by
  cases u <;> cases x <;> cases y <;> first | rfl | contradiction

theorem digit_pair {u v x y : Bool} (d : u ≠ v)
    (h : digit u x ≤ digit u y) (h' : digit v x ≤ digit v y) : x = y := by
  cases u <;> cases v <;> cases x <;> cases y <;> first | rfl | contradiction

/-- Binary rank after exclusive-or with a mask. -/
def rank : {k : ℕ} → Bits k → Bits k → ℕ
  | 0, _, _ => 0
  | _ + 1, u, x => 2 * rank (dropBit u) (dropBit x) + digit (u 0) (x 0)

/-- Number of possible strings on the coordinates where the masks agree. -/
def capacity : {k : ℕ} → Bits k → Bits k → ℕ
  | 0, _, _ => 1
  | _ + 1, u, v => capacity (dropBit u) (dropBit v) * (if u 0 = v 0 then 2 else 1)

/-- Compression deleting coordinates where the masks disagree. -/
def pack : {k : ℕ} → Bits k → Bits k → Bits k → ℕ
  | 0, _, _, _ => 0
  | _ + 1, u, v, x =>
      let w := pack (dropBit u) (dropBit v) (dropBit x)
      if u 0 = v 0 then 2*w + digit false (x 0) else w

theorem rank_lt {k : ℕ} (u x : Bits k) : rank u x < 2^k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have h := ih (dropBit u) (dropBit x)
    have := digit_le (u 0) (x 0)
    rw [rank, pow_succ]
    omega

theorem rank_inj {k : ℕ} {u x y : Bits k} (h : rank u x = rank u y) : x = y := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    rw [rank, rank] at h
    have hx := digit_le (u 0) (x 0)
    have hy := digit_le (u 0) (y 0)
    exact same_bits (ih (u := dropBit u) (by omega)) (digit_inj (u := u 0) (by omega))

theorem pack_lt {k : ℕ} (u v x : Bits k) : pack u v x < capacity u v := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have h := ih (dropBit u) (dropBit v) (dropBit x)
    have := digit_le false (x 0)
    simp only [pack, capacity]
    split <;> omega

theorem pair_inj {k : ℕ} {u v x y : Bits k} (h : rank u x ≤ rank u y)
    (h' : rank v x ≤ rank v y) (eq : pack u v x = pack u v y) : x = y := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    rw [rank, rank] at h h'
    have hy := digit_le (u 0) (y 0)
    have hy' := digit_le (v 0) (y 0)
    have fx := digit_le false (x 0)
    have fy := digit_le false (y 0)
    simp only [pack] at eq
    have tp : pack (dropBit u) (dropBit v) (dropBit x) =
        pack (dropBit u) (dropBit v) (dropBit y) := by split at eq <;> omega
    have ts := ih (by omega) (by omega) tp
    refine same_bits ts ?_
    rw [ts] at h h'
    split at eq
    · exact digit_inj (u := false) (by omega)
    · exact digit_pair (by assumption) (Nat.le_of_add_le_add_left h)
        (Nat.le_of_add_le_add_left h')

theorem card_masks (k : ℕ) : Fintype.card (Bits k) = 2^k := by
  simp [Bits]

theorem mask_sum {k : ℕ} (u : Bits k) : ∑ v : Bits k, capacity u v = 3^k := by
  induction k with
  | zero => simp [capacity]
  | succ k ih =>
    let e := Fin.consEquiv (n := k) (fun _ => Bool)
    have h (b : Bool) (w : Bits k) :
        capacity u (e (b,w)) = capacity (dropBit u) w * (if u 0 = b then 2 else 1) := by
      have hb : e (b,w) 0 = b := Fin.cons_zero (α := fun _ : Fin (k+1) => Bool) b w
      have hw : dropBit (e (b,w)) = w := funext fun _ => Fin.cons_succ (α := fun _ : Fin (k+1) => Bool) b w _
      rw [capacity, hb, hw]
    rw [← Equiv.sum_comp e (capacity u), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [h, ← Finset.sum_mul, ih]
    rw [pow_succ]
    cases u 0 <;> simp <;> omega

end Permutations
