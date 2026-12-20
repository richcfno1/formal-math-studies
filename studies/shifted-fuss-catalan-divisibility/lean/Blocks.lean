import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Ballot
open Finset Filter Topology

open ArithmeticFunction ArithmeticFunction.vonMangoldt

def shell (m : ℕ) := Ico (m^16) ((m+1)^16)

theorem partition_shell (p : ℕ) : ∃! m, p ∈ (shell m : Set ℕ) := by
  let P := fun m : ℕ => m^16 ≤ p
  let m := Nat.findGreatest P p
  have hmin : P m := Nat.findGreatest_spec (Nat.zero_le _) (by simp [P])
  have hmax : p < (m+1)^16 := by
    by_contra! hh
    exact Nat.findGreatest_is_greatest (P:=P) (n:=p) (Nat.lt_succ_self m)
      ((Nat.le_self_pow (by decide : 16 ≠ 0) _).trans hh) hh
  refine ⟨m,mem_Ico.mpr ⟨hmin,hmax⟩,?_⟩
  intro n hn
  have hx := mem_Ico.mp (show p ∈ shell n from hn)
  apply le_antisymm
  · exact Nat.le_findGreatest (P:=P) ((Nat.le_self_pow (by decide : 16 ≠ 0) n).trans hx.1) hx.1
  · by_contra! he
    exact hx.2.not_ge ((Nat.pow_le_pow_left he 16).trans hmin)

variable (q : ℕ)

def primes (m : ℕ) : Finset ℕ :=
  (shell m).filter fun p => p.Prime ∧ (p : ZMod q) = -1

theorem mem_primes {m p : ℕ} :
    p ∈ primes q m ↔ (m^16 ≤ p ∧ p < (m+1)^16) ∧ p.Prime ∧ (p : ZMod q) = -1 := by
  simp only [primes,shell,mem_filter,mem_Ico]

def weight (p : ℕ) : ℝ :=
  (if p.Prime then residueClass (-1:ZMod q) p else 0) / p

theorem weight_nonneg (p : ℕ) : 0 ≤ weight q p := by
  unfold weight
  apply div_nonneg _ (Nat.cast_nonneg _)
  split
  · exact residueClass_nonneg _ _
  · exact le_rfl

theorem nonsummable_weight [NeZero q] : ¬Summable fun m : ℕ => ∑ p ∈ primes q m, weight q p := by
  intro h
  apply not_summable_residueClass_prime_div (show IsUnit (-1:ZMod q) from isUnit_one.neg)
  change Summable (weight q)
  refine (summable_partition (f:=weight q) (s:=fun m => (shell m : Set ℕ))
    (weight_nonneg q) partition_shell).mpr ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  simp_rw [Finset.tsum_subtype']
  apply h.congr
  intro m
  apply Finset.sum_filter_of_ne
  intro p _ hp
  by_contra hx
  apply hp
  by_cases h₁ : p.Prime
  · have h₂ : (p:ZMod q) ≠ -1 := fun h => hx ⟨h₁,h⟩
    simp [weight,residueClass,h₁,h₂]
  · simp [weight,h₁]

theorem weight_bound {m p : ℕ} (hm : 0 < m) (hp : p ∈ primes q m) :
    weight q p ≤ 16*(m:ℝ) / (m:ℝ)^16 := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (mem_primes q).mp hp
  have he : weight q p = Real.log p / p := by
    simp [weight,residueClass,h₃,h₄,vonMangoldt_apply_prime h₃]
  rw [he]
  have h : (0:ℝ) < p := by exact_mod_cast h₃.pos
  apply div_le_div₀ (by positivity) _ (by positivity) (by exact_mod_cast h₁)
  calc
    _ ≤ Real.log (((m:ℝ)+1)^16) := Real.log_le_log h (by exact_mod_cast h₂.le)
    _ = 16 * Real.log ((m:ℝ)+1) := by rw [Real.log_pow];norm_num
    _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)+1)]

theorem large_shell [NeZero q] (N : ℕ) : ∃ m > N, m^13 ≤ (primes q m).card := by
  by_contra! h
  apply nonsummable_weight q
  apply (summable_nat_add_iff (N+1)).mp
  have hs := (summable_nat_add_iff (N+1)).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine Summable.of_nonneg_of_le (fun m => sum_nonneg fun p _ => weight_nonneg q p)
    (fun m => ?_) (hs.mul_left 16)
  generalize hm : m + (N+1) = t
  have ht : 0 < t := by omega
  have hc := h t (by omega)
  calc
    _ ≤ ∑ _ ∈ primes q t, 16*(t:ℝ) / (t:ℝ)^16 := by
      exact sum_le_sum fun _ he => weight_bound q ht he
    _ ≤ (t:ℝ)^13 * (16*(t:ℝ) / (t:ℝ)^16) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc.le) (by positivity)
    _ = _ := by have : (0:ℝ)<t := by positivity
                field_simp

end Ballot
