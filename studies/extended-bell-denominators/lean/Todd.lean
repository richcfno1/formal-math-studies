import Pairs
import Mathlib.NumberTheory.Padics.PadicVal.Basic

noncomputable section
namespace ExtendedBell
open Finset


def primes (w : ℕ) := (range (w+2)).filter Nat.Prime
def todd (w : ℕ) := ∏ p ∈ primes w, p^(w/(p-1))

variable {K : Params} {w n m p : ℕ}

theorem todd_pos (w : ℕ) : 0 < todd w := by
  apply prod_pos
  intro p hp
  exact pow_pos (mem_filter.mp hp).2.pos _

theorem todd_at (w : ℕ) (h : p.Prime) : (todd w).factorization p = w/(p-1) := by
  unfold todd
  rw [Nat.factorization_prod_apply (fun r hr => (pow_pos (mem_filter.mp hr).2.pos _).ne')]
  by_cases a : p ∈ primes w
  · rw [sum_eq_single_of_mem p a]
    · rw [Nat.factorization_pow,h.factorization]
      simp
    intro q hq b
    rw [Nat.factorization_pow,(mem_filter.mp hq).2.factorization]
    simp [Ne.symm b]
  have t : w < p-1 := by
    simp only [primes,mem_filter,mem_range,h,and_true] at a
    omega
  rw [Nat.div_eq_of_lt t]
  apply sum_eq_zero
  intro q hq
  have b : q ≠ p := fun e => a (e ▸ hq)
  rw [Nat.factorization_pow,(mem_filter.mp hq).2.factorization]
  simp [Ne.symm b]

theorem cost_bound (p r : ℕ) (h : 1 ≤ p) : 1+r*(p-1) ≤ p^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have a : p = 1+(p-1) := by omega
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right p ih,Nat.le_mul_of_pos_right (r*(p-1)) h]

theorem single_cost (h : p.Prime) (a : ℕ) : (a+1).factorization p * (p-1) ≤ a := by
  have b := (h.pow_dvd_iff_le_factorization (Nat.succ_ne_zero a)).mpr
    (le_refl ((a+1).factorization p))
  have t := (cost_bound _ _ h.one_lt.le).trans (Nat.le_of_dvd (Nat.succ_pos _) b)
  omega

theorem total_cost (h : p.Prime) (K : Params) : (Q K 1).factorization p * (p-1) ≤ K.sum := by
  induction K using Multiset.induction_on with
  | empty => simp [Q_empty]
  | cons a K ih =>
    rw [one_cons,Nat.factorization_mul (Nat.succ_ne_zero a) (Q_pos _ _).ne',
      add_apply,add_mul,Multiset.sum_cons]
    exact Nat.add_le_add (single_cost h a) ih

theorem first_divides (a : K.sum ≤ w) : Q K 1 ∣ todd w := by
  apply (Nat.factorization_le_iff_dvd (Q_pos _ _).ne' (todd_pos _).ne').mp
  intro p
  by_cases h : p.Prime
  · rw [todd_at _ h,Nat.le_div_iff_mul_le (by have := h.two_le; omega)]
    exact (total_cost h K).trans a
  rw [Nat.factorization_eq_zero_of_not_prime _ h]
  exact Nat.zero_le _

theorem minimal_second (w m : ℕ) :
    (∀ K : Params, K.sum ≤ w → IntegerAt (m*B K 2)) ↔ todd w ∣ m := by
  constructor
  · intro h
    by_cases z : m = 0
    · rw [z]; exact dvd_zero _
    apply (Nat.factorization_le_iff_dvd (todd_pos _).ne' z).mp
    intro p
    by_cases b : p.Prime
    · rw [todd_at w b,← b.pow_dvd_iff_le_factorization z]
      have u := h (Multiset.replicate (w/(p-1)) (p-1)) (by
        rw [Multiset.sum_replicate,smul_eq_mul]
        exact Nat.div_mul_le_self _ _)
      have t := (obstruction _ _ _).mp u
      rw [Nat.sub_add_cancel b.one_lt.le] at t
      exact t
    rw [Nat.factorization_eq_zero_of_not_prime _ b]
    exact Nat.zero_le _
  intro h K a
  exact (second_obstruction K m).mpr (dvd_mul_of_dvd_left ((first_divides a).trans h) _)

end ExtendedBell
