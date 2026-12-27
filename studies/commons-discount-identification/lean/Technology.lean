import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J]

/-- The row j of A gives the elasticities with respect to surviving stock j. -/
abbrev Tech (J : Type) := Module.End ℝ (J → ℝ)

def entry (A : Tech J) (j k : J) := A (Pi.single k 1) j

def Interior (A : Tech J) : Prop :=
  (∀ j k, 0 < entry A j k) ∧ ∀ j, ∑ k, entry A j k < 1

def Positive (c : J → ℝ) : Prop := ∀ j, 0 < c j

def Patient (d : ℝ) : Prop := 0 < d ∧ d < 1

def pair (v w : J → ℝ) := ∑ j, v j * w j

def forward (A : Tech J) (v : J → ℝ) (k : J) := ∑ j, entry A j k * v j

variable {A : Tech J} {v w c : J → ℝ}

theorem by_rows (A : Tech J) (v : J → ℝ) (j : J) :
    A v j = ∑ k, entry A j k * v k := by
  have hv : (∑ k, v k • (Pi.single k 1 : J → ℝ)) = v := by
    ext i
    simp [Pi.single_apply]
  calc
    A v j = A (∑ k, v k • (Pi.single k 1 : J → ℝ)) j := by rw [hv]
    _ = _ := by simp [entry, map_sum, mul_comm]

theorem transpose_pair (A : Tech J) (v w : J → ℝ) :
    pair v (forward A w) = pair (A v) w := by
  simp only [pair, forward, by_rows A v, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem forward_mono (hA : Interior A) (h : v ≤ w) : forward A v ≤ forward A w :=
  fun k => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hA.1 j k).le

theorem pair_mono (hc : Positive c) (h : v ≤ w) : pair c v ≤ pair c w :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hc j).le

theorem pair_strict (hc : Positive c) (h : v ≤ w) {j : J} (hj : v j < w j) :
    pair c v < pair c w :=
  sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (h k) (hc k).le)
    ⟨j, mem_univ j, mul_lt_mul_of_pos_left hj (hc j)⟩

theorem acts_positive [Nonempty J] (hA : Interior A) (hv : Positive v) : Positive (A v) := by
  intro j
  rw [by_rows]
  exact sum_pos (fun k _ => mul_pos (hA.1 j k) (hv k)) univ_nonempty

theorem row_bound (hA : Interior A) (v : J → ℝ) (j : J)
    (h : ∀ k, v j ≤ v k) (hj : v j ≤ 0) : v j ≤ A v j := by
  rw [by_rows]
  calc
    v j ≤ (∑ k, entry A j k) * v j := by
      simpa using (mul_le_mul_of_nonpos_right (hA.2 j).le hj)
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hA.1 j k).le

end Commons
