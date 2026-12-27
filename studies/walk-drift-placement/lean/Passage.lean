import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.SpecificLimits.Basic

/-! The first-passage functional is the limit of finite-horizon expectations. -/
noncomputable section
namespace Drift
open Filter Topology

abbrev Profile := ℕ → ℝ
abbrev Plan := ℕ → ℕ

variable (a : Profile) (N : ℕ)

/-- Expected cost of crossing the next edge, starting at its left endpoint. -/
def increment : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + a (n+1) * (1 + increment n)

def cost : ℕ → ℝ
  | 0 => 0
  | n+1 => cost n + increment a n

def remaining (i : ℕ) := cost a N - cost a i

def update (v : Profile) (i : ℕ) :=
  if i < N then
    if i = 0 then 1 + v 1
    else 1 + (v (i+1) + a i * v (i-1)) / (1 + a i)
  else 0

/-- Value at state i for the hitting time capped at t steps. -/
def capped : ℕ → Profile
  | 0 => fun _ => 0
  | t+1 => update a N (capped t)

def expected (i : ℕ) := ⨆ t, capped a N t i

variable (ha : ∀ n, 0 ≤ a n)
include ha

theorem increment_pos (i : ℕ) : 0 < increment a i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih =>
    rw [increment]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (ha _) (add_nonneg zero_le_one ih.le))

theorem cost_mono : Monotone (cost a) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [cost]
  exact le_add_of_nonneg_right (increment_pos a ha i).le

theorem update_mono {v w : Profile} (h : ∀ i ≤ N, v i ≤ w i) {i : ℕ} (_hi : i ≤ N) :
    update a N v i ≤ update a N w i := by
  unfold update
  split
  · split
    · exact add_le_add le_rfl (h _ (by omega))
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (add_le_add (h _ (by omega)) (mul_le_mul_of_nonneg_left (h _ (by omega)) (ha _)))
        (add_nonneg zero_le_one (ha _)))
  · exact le_rfl

theorem bellman {i : ℕ} (hi : i ≤ N) :
    update a N (remaining a N) i = remaining a N i := by
  unfold update remaining
  split
  · cases i with
    | zero => simp [cost,increment]
    | succ i =>
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,cost,increment]
      have hp : 0 < 1 + a (i+1) := add_pos_of_pos_of_nonneg zero_lt_one (ha _)
      field_simp
      ring
  · have : i = N := by omega
    simp [this]

theorem cap_mono (i : ℕ) (hi : i ≤ N) : Monotone (fun t => capped a N t i) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t generalizing i with
  | zero =>
    simp only [capped,update,mul_zero,add_zero,zero_div]
    split <;> simp
  | succ t ih => exact update_mono a N ha ih hi

theorem cap_bound (t i : ℕ) (hi : i ≤ N) : capped a N t i ≤ remaining a N i := by
  induction t generalizing i with
  | zero => exact sub_nonneg.mpr (cost_mono a ha hi)
  | succ t ih => exact (update_mono a N ha ih hi).trans_eq (bellman a N ha hi)

theorem cap_limit (i : ℕ) (hi : i ≤ N) :
    Tendsto (fun t => capped a N t i) atTop (𝓝 (expected a N i)) :=
  tendsto_atTop_ciSup (cap_mono a N ha i hi)
    ⟨remaining a N i,by rintro _ ⟨t,rfl⟩; exact cap_bound a N ha t i hi⟩

theorem expected_step (i : ℕ) (hi : i ≤ N) :
    expected a N i = update a N (expected a N) i := by
  have h : Tendsto (fun t => capped a N (t+1) i) atTop (𝓝 (expected a N i)) :=
    (cap_limit a N ha i hi).comp (tendsto_atTop_mono (f := id) (fun n => Nat.le_succ n)
      tendsto_id)
  apply tendsto_nhds_unique h
  simp only [capped, update]
  split
  · split
    · exact tendsto_const_nhds.add (cap_limit a N ha 1 (by omega))
    · exact tendsto_const_nhds.add (((cap_limit a N ha _ (by omega)).add
        (tendsto_const_nhds.mul (cap_limit a N ha _ (by omega)))).div_const _)
  · exact tendsto_const_nhds

theorem expected_edge (i : ℕ) (hi : i < N) :
    expected a N i = increment a i + expected a N (i+1) := by
  induction i with
  | zero => simpa [update,hi,increment] using expected_step a N ha 0 hi.le
  | succ i ih =>
    have h := expected_step a N ha (i+1) hi.le
    simp only [update,hi,↓reduceIte,Nat.succ_ne_zero,Nat.add_sub_cancel,ih (by omega)] at h
    have hp : 0 < 1 + a (i+1) := add_pos_of_pos_of_nonneg zero_lt_one (ha _)
    field_simp at h
    rw [increment]
    linarith only [h]

theorem expected_cost : expected a N 0 = cost a N := by
  have hs (i : ℕ) (hi : i ≤ N) : expected a N 0 = cost a i + expected a N i := by
    induction i with
    | zero => simp [cost]
    | succ i ih =>
      rw [ih (by omega),expected_edge a N ha i hi,cost,add_assoc]
  have h := expected_step a N ha N le_rfl
  simp [update] at h
  simpa [h] using hs N le_rfl

end Drift
