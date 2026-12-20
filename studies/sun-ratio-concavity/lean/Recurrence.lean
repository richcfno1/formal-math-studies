import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/- The generalized sum and its four-term recurrence, proved coefficient by coefficient. -/
namespace Sun
noncomputable section
open Finset

def R (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * ((n+k).choose k : ℝ) / (2*k-1) * x^k

def g (n k : ℕ) : ℝ := (n+k).choose (2*k)
def c (k : ℕ) : ℝ := (k.centralBinom : ℝ) / (2*k-1)

theorem expand (x : ℝ) (n m : ℕ) (h : n < m) :
    R x n = ∑ k ∈ range m, c k * g n k * x^k := by
  unfold R
  trans ∑ k ∈ range (n+1), c k * g n k * x^k
  · apply sum_congr rfl
    intro k _
    have q : (n+k).choose (2*k) * k.centralBinom = (n+k).choose k * n.choose k := by
      simpa only [Nat.centralBinom, Nat.add_sub_cancel, show 2*k-k = k by omega]
        using Nat.choose_mul (n:=n+k) (k:=2*k) (s:=k) (by omega)
    have w : g n k * (k.centralBinom : ℝ) = ((n+k).choose k : ℝ) * n.choose k := by
      unfold g
      exact_mod_cast q
    unfold c
    rw [mul_comm (n.choose k : ℝ), ← w]
    ring
  · apply sum_subset (range_mono h)
    intro k _ hk
    have hnk : n < k := by simp at hk; omega
    simp [g, Nat.choose_eq_zero_of_lt (show n+k < 2*k by omega)]

theorem c_next (k : ℕ) : ((k : ℝ)+1)*c (k+1) = (4*k-2)*c k := by
  have e : ((k : ℝ)+1)*((k+1).centralBinom : ℝ) = 2*(2*k+1)*k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have h : 2*(k:ℝ)-1 ≠ 0 := by
    rcases k with _|k
    · norm_num
    push_cast
    linarith [(Nat.cast_nonneg (α:=ℝ) k)]
  unfold c
  push_cast
  rw [← mul_div_assoc, e, show 4*(k:ℝ)-2 = 2*(2*k-1) by ring,
      show 2*((k:ℝ)+1)-1 = 2*k+1 by ring]
  field_simp

theorem g_diff (n k : ℕ) :
    g (n+2) (k+1) - 2*g (n+1) (k+1) + g n (k+1) = g (n+1) k := by
  unfold g
  rw [show n+2+(k+1) = (n+1+k).succ.succ by omega,
      show n+1+(k+1) = (n+1+k).succ by omega,
      show n+(k+1) = n+1+k by omega, show 2*(k+1) = (2*k).succ.succ by omega]
  simp only [Nat.choose_succ_succ, Nat.cast_add]
  ring

theorem g_step (n k : ℕ) :
    ((n:ℝ)+2-k)*g (n+2) k = ((n:ℝ)+2+k)*g (n+1) k := by
  unfold g
  by_cases hk : k ≤ n+2
  · have q := Nat.choose_mul_succ_eq (n+1+k) (2*k)
    rw [show n+1+k+1 = n+2+k by omega] at q
    have eq := congrArg Nat.cast (α:=ℕ) (β:=ℝ) q
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at eq
    push_cast at eq
    linear_combination -eq
  · simp [Nat.choose_eq_zero_of_lt (show n+2+k < 2*k by omega),
      Nat.choose_eq_zero_of_lt (show n+1+k < 2*k by omega)]

theorem difference (x : ℝ) (n m : ℕ) (h : n+2 ≤ m) :
    R x (n+2) - 2*R x (n+1) + R x n =
      x * ∑ k ∈ range m, c (k+1) * g (n+1) k * x^k := by
  rw [expand x (n+2) (m+1) (by omega),expand x (n+1) (m+1) (by omega),
      expand x n (m+1) (by omega),mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
      sum_range_succ',mul_sum]
  have gz (a : ℕ) : g a 0 = 1 := by simp [g]
  rw [gz,gz,gz,show c 0 * 1 * x^0 - 2*(c 0 * 1 * x^0) + c 0 * 1 * x^0 = 0 by ring,add_zero]
  apply sum_congr rfl
  intro k _
  rw [← g_diff n k,pow_succ]
  ring

theorem coefficient (n k : ℕ) :
    ((n:ℝ)+3)*(c (k+1)*g (n+2) k) - ((n:ℝ)+1)*(c (k+1)*g (n+1) k) =
    (4*n+6)*(c k*g (n+2) k) - (4*n+10)*(c k*g (n+1) k) := by
  apply mul_left_cancel₀ (show (k:ℝ)+1 ≠ 0 by positivity)
  linear_combination (((n:ℝ)+3)*g (n+2) k - (n+1)*g (n+1) k) * c_next k -
    6 * c k * g_step n k

theorem recurrence (x : ℝ) (n : ℕ) :
    ((n:ℝ)+3)*R x (n+3) = ((3+4*x)*n+7+6*x)*R x (n+2) -
      ((3+4*x)*n+5+10*x)*R x (n+1) + (n+1:ℝ)*R x n := by
  have q : ((n:ℝ)+3)*(R x (n+3) - 2*R x (n+2) + R x (n+1)) -
      (n+1:ℝ)*(R x (n+2) - 2*R x (n+1) + R x n) =
      x*((4*n+6:ℝ)*R x (n+2) - (4*n+10:ℝ)*R x (n+1)) := by
    rw [difference x (n+1) (n+3) (by omega), difference x n (n+3) (by omega),
        expand x (n+2) (n+3) (by omega), expand x (n+1) (n+3) (by omega)]
    simp only [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    linear_combination x*x^k * coefficient n k
  linear_combination q

end
end Sun
