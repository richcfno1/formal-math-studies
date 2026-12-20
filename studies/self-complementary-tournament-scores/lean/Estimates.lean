import Shuffle
import Half
import Factor
namespace Score
noncomputable section
open Finset

theorem prefix_central (n : ℕ) : prefixMass B n = 2*n*B n := by
  induction n with
  | zero => simp [prefixMass]
  | succ n ih =>
    have h : prefixMass B (n+1) = 4 * prefixMass B n + 4*B n := by
      unfold prefixMass
      rw [sum_range_succ,mul_sum]
      congr 1
      · apply sum_congr rfl
        intro i hi
        rw [show n+1-i=n-i+1 by have := mem_range.mp hi; omega,pow_succ]
        ring
      · simp [mul_comm]
    rw [h,ih,mul_assoc 2 (n+1),show (n+1)*B (n+1)=2*(2*n+1)*B n from Nat.succ_mul_centralBinom_succ n]
    ring

theorem point_sum (r : Bool) (a : ℕ → ℕ) (n : ℕ) :
    conv a (K r) n = ∑ j ∈ range n, a j * K r (n-j) := by
  rw [conv,sum_range_succ,Nat.sub_self,zero_K,mul_zero,add_zero]

theorem first_all (n : ℕ) (hn : 0 < n) : K false n = 4^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have q := (ordinary_point n).trans (prefix_central n).symm
    rw [point_sum,prefixMass] at q
    cases n with
    | zero => omega
    | succ n =>
      rw [sum_range_succ',sum_range_succ', Nat.sub_zero, show B 0 = 1 from
        Nat.centralBinom_zero, one_mul,one_mul] at q
      have t : (∑ j ∈ range n, B (j+1)*K false (n+1-(j+1))) =
          ∑ j ∈ range n, B (j+1)*4^(n+1-(j+1)) := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [ih _ (by omega) (by omega)]
      rw [t] at q
      exact Nat.add_left_cancel q

theorem mark_bounds (n : ℕ) :
    prefixMass (count Good) n ≤ 4*(n*count Good n) ∧
    n*count Good n ≤ prefixMass (count Good) n := by
  have p := positive_point n
  rw [point_sum] at p
  have l : prefixMass (count Good) n ≤ 2 * (2*n*count Good n) := by
    rw [← p,mul_sum]
    apply sum_le_sum
    intro j hj
    have g := (k_bounds (n-j)).2
    rw [first_all _ (by have := mem_range.mp hj; omega)] at g
    rw [mul_left_comm 2]
    exact Nat.mul_le_mul_left _ g
  have u : 2*n*count Good n ≤ prefixMass (count Good) n := by
    rw [← p]
    apply sum_le_sum
    intro j hj
    have g := (k_bounds (n-j)).1
    rw [first_all _ (by have := mem_range.mp hj;omega)] at g
    exact Nat.mul_le_mul_left _ g
  rw [mul_assoc 2 n] at l u
  omega

theorem estimates : Estimates A := by
  rw [← funext half_count]
  exact ⟨init_count,fun n => (sandwich n).1,fun n => (sandwich n).2,
    fun n => (mark_bounds n).1,fun n => (mark_bounds n).2⟩
end
end Score
