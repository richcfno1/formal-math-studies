import Rank
import Parallel

namespace Pyramid
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000

variable {x i j n k d : ℕ}

theorem valid_iff (n k x : ℕ) : (valid n k).testBit x ↔ Good n k x := by
  induction n generalizing k x with
  | zero =>
    have z : Good 0 k x ↔ x = 0 ∧ k = 0 := by
      unfold Good; simp [rank]; omega
    rw [z, valid]
    split <;> simp_all [Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ n ih =>
    rw [valid]
    split
    · rename_i big
      simp
      intro h
      have e := h.2.2 (n+1) (by omega)
      have := h.2.1
      omega
    rename_i small
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    by_cases h : x < 2^n
    · have a : rank x (n+1) = rank x n := by simp [rank, Nat.testBit_lt_two_pow h]
      have b : x < 2^(n+1) := by rw [Nat.pow_succ]; omega
      have e : ¬ (if k=0 then 0 else valid n (k-1) <<< (2^n)).testBit x := by
        split <;> simp [Nat.not_le.mpr h]
      rw [or_iff_left e]
      constructor
      · rintro ⟨_,he,hb⟩
        refine ⟨b, a.trans he, fun j hj => ?_⟩
        by_cases hjn : j ≤ n
        · exact hb j hjn
        · rw [show j = n+1 by omega, a, he]; omega
      · rintro ⟨_,he,hb⟩
        exact ⟨h,a.symm.trans he,fun j hj => hb j (by omega)⟩
    have e : ¬ Good n k x := fun e => h e.1
    rw [or_iff_right e]
    by_cases b : x < 2^(n+1)
    · have hr : rank x (n+1) = rank (x - 2^n) n + 1 := by
        rw [rank_sub (by omega) (by omega), rank, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) b]
        rfl
      split
      · rename_i zk; simp
        intro hh; have := hh.2.1; omega
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨_,_,he,hb⟩
        refine ⟨b,by omega,fun j hj => ?_⟩
        by_cases hjn : j ≤ n
        · rw [← rank_sub (show 2^n ≤ x by omega) hjn]; exact hb j hjn
        · rw [show j=n+1 by omega, hr, he]; omega
      · rintro ⟨_,he,hb⟩
        refine ⟨by omega,by rw [Nat.pow_succ] at b; omega,by omega,fun j hj => ?_⟩
        rw [rank_sub (by omega) hj]; exact hb j (by omega)
    · have e : ¬ Good (n+1) k x := fun e => b e.1
      have e' : ¬ Good n (k-1) (x - 2^n) := by
        intro hh; have := hh.1; rw [Nat.pow_succ] at b; omega
      split <;> simp [e,ih,e']

theorem bits_iff (i k x : ℕ) (h : x < 2^(i+k+2)) :
    (bits i k).testBit x ↔ x.testBit i = false ∧ x.testBit (i+1) = false := by
  induction k generalizing x with
  | zero =>
    rw [bits, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    constructor
    · intro hl
      exact ⟨Nat.testBit_lt_two_pow hl, Nat.testBit_lt_two_pow (by rw [Nat.pow_succ]; omega)⟩
    · intro ⟨h₀,h₁⟩
      have a : x < 2^(i+1) := by
        apply Nat.lt_of_not_ge; intro hh
        have b := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hh h
        simp [h₁] at b
      apply Nat.lt_of_not_ge; intro hh
      have b := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hh a
      simp [h₀] at b
  | succ k ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases hx : x < 2^(i+k+2)
    · rw [ih _ hx, or_iff_left (by omega)]
    · have y : x - 2^(i+k+2) < 2^(i+k+2) := by
        rw [show i + (k+1) + 2 = i+k+2+1 by omega, Nat.pow_succ] at h; omega
      have t (j : ℕ) (hj : j ≤ i+1) : (x - 2^(i+k+2)).testBit j = x.testBit j := by
        have b := Nat.testBit_two_pow_add_gt (show j < i+k+2 by omega) (x - 2^(i+k+2))
        rw [Nat.add_sub_cancel' (by omega)] at b; exact b.symm
      have a : (bits i k).testBit x = false := by
        clear y t h ih
        induction k generalizing x with
        | zero =>
          rw [bits, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
          have := Nat.pow_le_pow_right (n:=2) (by decide) (show i ≤ i+0+2 by omega)
          simp [show ¬ x < 2^i by omega]
        | succ k ih =>
          rw [show i + (k+1) + 2 = i+k+2+1 by omega, Nat.pow_succ] at hx
          rw [bits, Nat.testBit_or, Nat.testBit_shiftLeft, ih _ (by omega), ih _ (by omega)]
          simp
      rw [ih _ y, t i (by omega), t (i+1) (by omega), a]
      simp [show 2^(i+k+2) ≤ x by omega]

theorem shift_iff (t : ℕ) (hi : i+2 ≤ d) (hx : x < 2^d) :
    (shift d i t).testBit x ↔ Peak x i ∧ t.testBit (cut x i) := by
  rw [shift, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, bits_iff _ _ _ (by rw [show i+(d-i-2)+2 = d by omega]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx)]
  unfold Peak cut
  by_cases h : 2^(i+1) ≤ x
  · have a := Nat.testBit_two_pow_add_gt (show i < i+1 by omega) (x - 2^(i+1))
    have b := Nat.testBit_two_pow_add_eq (x - 2^(i+1)) (i+1)
    rw [Nat.add_sub_cancel' h] at a b
    have e : 2^i ≤ x := by rw [Nat.pow_succ] at h; omega
    rw [← a,b]
    simp [h, e, and_comm, and_left_comm]
  · simp [h, Nat.testBit_lt_two_pow (Nat.lt_of_not_ge h)]

end
end Pyramid
