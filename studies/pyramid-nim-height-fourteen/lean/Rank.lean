import Mathlib.Data.Nat.Bits
import Mathlib.Data.Finset.Card

namespace Pyramid
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000

def rank (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => rank x i + (x.testBit i).toNat

def Peak (x i : ℕ) : Prop :=
  x.testBit i = false ∧ x.testBit (i+1) = true

def cut (x i : ℕ) : ℕ := x - 2^i

def Good (d k x : ℕ) : Prop :=
  x < 2^d ∧ rank x d = k ∧ ∀ j ≤ d, 2 * rank x j ≤ j + 1

variable {x i j n k d : ℕ}

theorem rank_bound (x : ℕ) (h : i ≤ j) :
    rank x i ≤ rank x j ∧ rank x j ≤ rank x i + (j-i) := by
  induction j, h using Nat.le_induction with
  | base => omega
  | succ j hij ih => rw [rank]; cases x.testBit j <;> simp <;> omega

theorem rank_le (x i : ℕ) : rank x i ≤ i := by
  simpa [rank] using (rank_bound x (Nat.zero_le i)).2

theorem rank_eq (x y : ℕ) (h : ∀ j < i, x.testBit j = y.testBit j) :
    rank x i = rank y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rank, rank, ih (fun j hj => h j (by omega)), h i (by omega)]

theorem rank_sub (h : 2^n ≤ x) (hi : i ≤ n) : rank (x - 2^n) i = rank x i := by
  apply rank_eq
  intro j hj
  have hp := Nat.testBit_two_pow_add_gt (show j < n by omega) (x - 2^n)
  rw [Nat.add_sub_cancel' h] at hp
  exact hp.symm

theorem peak_size (h : Peak x i) : 2^(i+1) ≤ x :=
  Nat.ge_two_pow_of_testBit h.2

theorem cut_test (h : Peak x i) (j : ℕ) :
    (cut x i).testBit j =
      if j = i then true else if j = i+1 then false else x.testBit j := by
  let a := x / 2^(i+2)
  let b := x % 2^(i+2)
  have hb : b < 2^(i+2) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have he : x = 2^(i+2) * a + b := (Nat.div_add_mod _ _).symm
  have h0 := h.1
  have h1 := h.2
  rw [he, Nat.testBit_two_pow_mul_add a hb, ite_eq_left (by omega)] at h0 h1
  have lb := Nat.ge_two_pow_of_testBit h1
  have hp : (b - 2^(i+1)).testBit i = false := by
    rw [← Nat.testBit_two_pow_add_gt (show i < i+1 by omega), Nat.add_sub_cancel' lb, h0]
  have bp : b - 2^(i+1) < 2^i := by
    apply Nat.lt_of_not_ge; intro hh
    have e := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hh
      (by rw [Nat.pow_succ 2 (i+1)] at hb; omega)
    simp [hp] at e
  have hbi : 2^i ≤ b := by rw [Nat.pow_succ] at lb; omega
  have hh : b-2^i < 2^(i+1) := by rw [Nat.pow_succ] at lb bp ⊢; omega
  unfold cut
  rw [he, Nat.add_sub_assoc hbi, Nat.testBit_two_pow_mul_add a
    (show b-2^i < 2^(i+2) by omega), Nat.testBit_two_pow_mul_add a hb]
  split
  · by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by rw [Nat.pow_succ] at lb; omega) hh
    rw [ite_eq_right hji]
    split
    · subst j; exact Nat.testBit_lt_two_pow hh
    · have t := Nat.testBit_two_pow_add_gt (show j < i by omega) (b - 2^i)
      rw [Nat.add_sub_cancel' hbi] at t
      exact t.symm
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem cut_rank (h : Peak x i) (j : ℕ) :
    rank (cut x i) j = rank x j + if j = i+1 then 1 else 0 := by
  induction j with
  | zero => simp [rank]
  | succ j ih =>
    rw [rank, ih, cut_test h, rank]
    by_cases e : j = i
    · subst j; simp [h.1]
    by_cases e' : j = i+1
    · subst j; simp [h.2]
    simp [e, e']

end
end Pyramid
