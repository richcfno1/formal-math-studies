import Production

open Finset
namespace CatalanHankel
variable {R : Type*} [CommRing R]

variable (A B : R)

def dual (n : ℕ) : ℕ → R
  | 0 => row A B n 1
  | 1 => row A B n 0 + (3-A)*row A B n 1 + row A B n 2
  | r+2 => row A B n (r+1) + (2+B)*row A B n (r+2) + row A B n (r+3)

theorem dual_zero (n : ℕ) : dual A B (n+1) 0 =
    (A-1)*dual A B n 0 + dual A B n 1 := by
  simp only [dual, row_tail]
  ring

theorem dual_one (n : ℕ) : dual A B (n+1) 1 =
    (2*A+B-2)*dual A B n 0 + 2*dual A B n 1 + dual A B n 2 := by
  simp only [dual,row_zero,row_tail]
  ring

theorem dual_two (n : ℕ) : dual A B (n+1) 2 =
    (A+B-1)*dual A B n 0 + dual A B n 1 + 2*dual A B n 2 + dual A B n 3 := by
  simp only [dual,row_tail]
  ring

theorem dual_tail (n r : ℕ) : dual A B (n+1) (r+3) =
    dual A B n (r+2) + 2*dual A B n (r+3) + dual A B n (r+4) := by
  simp only [dual,row_tail]
  ring

def pairing (N m n : ℕ) := ∑ r ∈ range N, row A B m r * dual A B n r

theorem flux (k m n : ℕ) :
    pairing A B (k+3) (m+1) n - pairing A B (k+3) m (n+1) =
      row A B m (k+3) * dual A B n (k+2) - row A B m (k+2) * dual A B n (k+3) := by
  induction k with
  | zero =>
    simp only [pairing, sum_range_succ,range_zero,sum_empty,dual_zero,dual_one,dual_two,
      row_zero,row_tail]
    ring
  | succ k ih =>
    have s : ∀ p q, pairing A B (k.succ+3) p q =
        pairing A B (k+3) p q + row A B p (k+3) * dual A B q (k+3) :=
      fun p q => sum_range_succ _ _
    rw [s,s,dual_tail,row_tail]
    linear_combination ih

theorem pairing_hankel (k m n : ℕ) (h : m+n ≤ k) :
    pairing A B (k+3) m n = transform (seed A B) (m+n) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.zero_add]
    unfold pairing
    rw [sum_range_succ',sum_eq_zero,zero_add,row_edge,one_mul,dual]
    · exact congrArg (fun f => transform f n) (show col A B 1 = seed A B by rw [col])
    intro r _
    rw [row_low A B (show 0 < r+1 by omega),zero_mul]
  | succ m ih =>
    have g := flux A B k m n
    rw [row_low A B (show m < k+3 by omega),row_low A B (show m < k+2 by omega),
      zero_mul,zero_mul,sub_zero] at g
    rw [sub_eq_zero.mp g,ih (n+1) (by omega),show m.succ+n=m+(n+1) by omega]

end CatalanHankel
