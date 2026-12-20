import Count
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

noncomputable section
open Finset Filter
open scoped Classical Topology Asymptotics
namespace PrimeMap

def density (n : ℕ) : ℝ := F n / (n:ℝ)

def Conjecture19 := ∃ c a : ℝ, (0 < c ∧ c < 1) ∧ (-(10:ℝ)^(-2:ℤ) < a ∧ a < -(10:ℝ)^(-3:ℤ)) ∧
  density ~[atTop] (fun n : ℕ => c * (n:ℝ)^a)

theorem density_eq (n : ℕ) :
    density n = (count (fun i => ∃ j, IsPrimePow (P^[j] i)) n : ℝ) / n := by
  unfold density F H
  congr 2
  rw [count_sum,count_sum]
  apply sum_congr rfl
  intro i hi
  simp only [visits_iff (show 0 < i from (mem_Ico.mp hi).1)]
  split_ifs <;> rfl

theorem density_half {n : ℕ} (h : 2 ≤ n) : 1/2 ≤ density n := by
  have a : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [density,le_div_iff₀ a]
  have t : (n:ℝ) ≤ 2*F n := by exact_mod_cast half h
  linarith

theorem not_sparse : ¬Tendsto density atTop (𝓝 0) := by
  intro h
  obtain ⟨n,u,v⟩ := ((eventually_ge_atTop 2).and
    (h.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))).exists
  exact v.not_ge (density_half u)

theorem no_negative_power (c a : ℝ) (h : a < 0) :
    ¬ density ~[atTop] (fun n : ℕ => c * (n:ℝ)^a) := by
  intro t
  apply not_sparse
  apply t.symm.tendsto_nhds
  have v := ((tendsto_rpow_neg_atTop (neg_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul c
  simpa [Function.comp_def] using v

theorem refuted : ¬Conjecture19 := by
  rintro ⟨c,a,_,⟨_,u⟩,v⟩
  exact no_negative_power c a (lt_trans u (by norm_num)) v

end PrimeMap
