import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace CF
noncomputable section
open Finset
open scoped goldenRatio

def a (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k * Nat.fib k * catalan (n-k)

def T (x : ℝ) (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * x^(n-k) * z k

def S (z : ℕ → ℝ) (k : ℕ) : ℝ := z (k+1)
def W (z : ℕ → ℝ) (k : ℕ) : ℝ := (k : ℝ) * z k
def C (k : ℕ) : ℝ := (catalan k : ℝ)
def B (x : ℝ) (n : ℕ) : ℝ := T x n C

theorem cat_rec (k : ℕ) :
    ((k : ℝ)+2) * C (k+1) = (4*(k : ℝ)+2) * C k := by
  have e := Nat.succ_mul_centralBinom_succ k
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom k] at e
  have g : (k+2) * catalan (k+1) = (4*k+2) * catalan k := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < k+1 by omega)
    rw [e]
    ring
  unfold C
  exact_mod_cast g

theorem T_step (x : ℝ) (n : ℕ) (z : ℕ → ℝ) :
    T x (n+1) z = x * T x n z + T x n (S z) := by
  unfold T
  let f (k : ℕ) := (n.choose k : ℝ) * x^(n+1-k) * z k
  have eq : ∑ k ∈ range (n+1+1), f k = x * ∑ k ∈ range (n+1), (n.choose k : ℝ) * x^(n-k) * z k := by
    rw [sum_range_succ,mul_sum]
    have h : f (n+1) = 0 := by simp [f]
    rw [h,add_zero]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    dsimp [f]
    rw [show n+1-i=n-i+1 by omega,pow_succ]
    ring
  rw [← eq,sum_range_succ',sum_range_succ' (f:=f),add_right_comm,← sum_add_distrib]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro i _
    simp only [f,S,Nat.choose_succ_succ',Nat.cast_add,Nat.add_sub_add_right]
    ring
  · simp only [f,Nat.choose_zero_right]

theorem T_weight (x : ℝ) (n : ℕ) (z : ℕ → ℝ) :
    T x (n+1) (W z) = ((n : ℝ)+1) * T x n (S z) := by
  unfold T W S
  rw [sum_range_succ',mul_sum]
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.add_sub_add_right]
  apply sum_congr rfl
  intro i _
  have eq : ((n:ℝ)+1) * (n.choose i:ℝ) =
      ((n+1).choose (i+1):ℝ) * ((i:ℝ)+1) := by exact_mod_cast Nat.add_one_mul_choose_eq n i
  push_cast
  linear_combination -x^(n-i) * z (i+1) * eq

theorem B_zero (x : ℝ) : B x 0 = 1 := by simp [B,T,C]
theorem B_one (x : ℝ) : B x 1 = x+1 := by
  rw [B,T_step]
  simp [T,C,S]

theorem B_rec (x : ℝ) (n : ℕ) :
    ((n:ℝ)+3) * B x (n+2) =
      ((2*x+4)*((n:ℝ)+1)+2*x+2) * B x (n+1) - x*(x+4)*((n:ℝ)+1)*B x n := by
  have h : T x (n+1) (W (S C)) + 2 * T x (n+1) (S C) =
      4 * T x (n+1) (W C) + 2 * T x (n+1) C := by
    unfold T
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    unfold W S
    linear_combination ((n+1).choose k : ℝ) * x^(n+1-k) * cat_rec k
  rw [T_weight,T_weight,T_step,T_step] at h
  unfold B
  rw [T_step x (n+1),T_step x n C,T_step x n (S C)]
  linear_combination h

theorem a_eq (n : ℕ) : (a n : ℝ) * (φ-ψ) = B φ n - B ψ n := by
  unfold a B T
  rw [Real.goldenRatio_sub_goldenConj,← sum_sub_distrib]
  push_cast
  rw [sum_mul,← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show n+1-1=n by omega,Nat.sub_sub_self h,Nat.choose_symm h,Real.coe_fib_eq]
  have hp : 0 < Real.sqrt 5 := by positivity
  unfold C
  field_simp

end
end CF
