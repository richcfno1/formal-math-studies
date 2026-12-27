import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Joint laws with a uniform first marginal and the ranks of the posterior. -/
namespace RankRisk
open Finset
noncomputable section
variable {n : ℕ} {Y : Type} [Fintype Y]

def Prob {I : Type} [Fintype I] (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def Ranked (m : Fin n → ℝ) : Prop := Prob m ∧ Antitone m

def u (n : ℕ) : ℝ := 1 / n

def Joint (J : Fin n → Y → ℝ) : Prop :=
  (∀ i y, 0 ≤ J i y) ∧ ∀ i, ∑ y, J i y = u n

/-- A posterior is recorded in decreasing order. The permutation sends a state to its rank. -/
structure Experiment (n : ℕ) (Y : Type) [Fintype Y] where
  w : Y → ℝ
  p : Y → Fin n → ℝ
  rank : Y → Equiv.Perm (Fin n)
  mass : Prob w
  ordered : ∀ y, Ranked (p y)
  prior : ∀ i, ∑ y, w y * p y (rank y i) = u n

def joint (E : Experiment n Y) (i : Fin n) (y : Y) : ℝ := E.w y * E.p y (E.rank y i)

def col (E : Experiment n Y) (y : Y) (i : Fin n) : ℝ := E.w y * E.p y i

def profile (E : Experiment n Y) (i : Fin n) : ℝ := ∑ y, col E y i

def cost (E : Experiment n Y) (F : (Fin n → ℝ) → ℝ) : ℝ := ∑ y, E.w y * F (E.p y)

theorem valid_joint (E : Experiment n Y) : Joint (joint E) :=
  ⟨fun _ y => mul_nonneg (E.mass.1 y) ((E.ordered y).1.1 _), E.prior⟩

theorem col_order (E : Experiment n Y) (y : Y) : Antitone (col E y) :=
  fun _ _ h => mul_le_mul_of_nonneg_left ((E.ordered y).2 h) (E.mass.1 y)

theorem profile_ranked (E : Experiment n Y) : Ranked (profile E) := by
  refine ⟨⟨fun i => sum_nonneg fun y _ => mul_nonneg (E.mass.1 y) ((E.ordered y).1.1 i), ?_⟩,
    fun _ _ h => sum_le_sum fun y _ => col_order E y h⟩
  unfold profile col
  rw [sum_comm]
  simp_rw [← mul_sum, fun y => (E.ordered y).1.2, mul_one]
  exact E.mass.2

variable [NeZero n]

theorem flat_sum : ∑ _i : Fin n, u n = 1 := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [u, h]

theorem flat_pos : 0 < u n := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _))

theorem flat_ranked : Ranked (fun _ : Fin n => u n) :=
  ⟨⟨fun _ => flat_pos.le, flat_sum⟩, fun _ _ _ => le_rfl⟩

/-- No regularity or positivity assumption on columns is needed. -/
theorem represent {J : Fin n → Y → ℝ} (h : Joint J) :
    ∃ E : Experiment n Y, joint E = J := by
  let w (y : Y) := ∑ i, J i y
  have hw : Prob w := by
    refine ⟨fun y => sum_nonneg (fun i _ => h.1 i y), ?_⟩
    unfold w
    rw [sum_comm]
    simp_rw [h.2]
    exact flat_sum
  let b (y : Y) (i : Fin n) := if w y = 0 then u n else J i y / w y
  have hb (y : Y) : Prob (b y) := by
    by_cases hz : w y = 0
    · simpa [b, hz] using (flat_ranked (n := n)).1
    · refine ⟨fun i => by simpa [b,hz] using div_nonneg (h.1 i y) (hw.1 y), ?_⟩
      simp only [b, ite_eq_right hz, ← sum_div]
      exact div_self hz
  have hz (y : Y) (i : Fin n) : w y * b y i = J i y := by
    unfold b
    split
    next he =>
      rw [he, zero_mul]
      exact ((sum_eq_zero_iff_of_nonneg (fun k _ => h.1 k y)).mp he i (mem_univ _)).symm
    next he => exact mul_div_cancel₀ _ he
  let e (y : Y) := Tuple.sortDesc (b y)
  let p (y : Y) := b y ∘ e y
  have hr (y : Y) : Ranked (p y) :=
    ⟨⟨fun _ => (hb y).1 _, (Equiv.sum_comp (e y) (b y)).trans (hb y).2⟩, Tuple.antitone_sortDesc _⟩
  have he (i : Fin n) (y : Y) : w y * p y ((e y).symm i) = J i y := by simp [p, hz]
  have hu (i : Fin n) : ∑ y, w y * p y ((e y).symm i) = u n := by simp_rw [he, h.2]
  exact ⟨⟨w,p,fun y => (e y).symm,hw,hr,hu⟩, funext fun i => funext (he i)⟩

end
end RankRisk
