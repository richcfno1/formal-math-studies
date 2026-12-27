import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reach of a weighted geometric median

A report i is restricted to a ball of radius D*r_i about the origin.
The proposed median is D times a unit vector. A further unrestricted
report has arbitrary location and weight B. All median statements use
the defining global minimum of the sum of distances.
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Spatial
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Finset I} {w r : I → ℝ} {z n : I → E}
variable {u v m : E} {D B : ℝ}

def Data (S : Finset I) (w r : I → ℝ) : Prop :=
  ∀ i ∈ S, 0 ≤ w i ∧ 0 ≤ r i

def Inside (S : Finset I) (r : I → ℝ) : Prop := ∀ i ∈ S, r i < 1

def Bounds (S : Finset I) (r : I → ℝ) (D : ℝ) (z : I → E) : Prop :=
  ∀ i ∈ S, ‖z i‖ ≤ D*r i

def loss (S : Finset I) (w : I → ℝ) (z : I → E) (y : E) :=
  ∑ i ∈ S, w i * ‖y-z i‖

def Held (S : Finset I) (w : I → ℝ) (z : I → E) (m : E) (B : ℝ) : Prop :=
  ∀ y : E, loss S w z m ≤ loss S w z y + B*‖y-m‖

def Reach (S : Finset I) (w r : I → ℝ) (D B : ℝ) (u : E) : Prop :=
  ∃ (z : I → E) (b : E), Bounds S r D z ∧
    ∀ y : E, loss S w z (D • u) + B*‖D • u-b‖ ≤ loss S w z y + B*‖y-b‖

omit [InnerProductSpace ℝ E] in
theorem travel (y m b : E) : ‖y-b‖ ≤ ‖y-m‖ + ‖m-b‖ := by
  exact (congrArg norm (sub_add_sub_cancel y m b)).ge.trans (norm_add_le _ _)

theorem reach_iff (hB : 0 ≤ B) :
    Reach S w r D B u ↔ ∃ z, Bounds S r D z ∧ Held S w z (D • u) B := by
  constructor
  · rintro ⟨z,b,hz,h⟩
    refine ⟨z,hz,fun y => ?_⟩
    linarith only [h y,mul_le_mul_of_nonneg_left (travel y (D • u) b) hB]
  rintro ⟨z,hz,h⟩
  exact ⟨z,D • u,hz,fun y => by simpa using h y⟩

omit [InnerProductSpace ℝ E] in
/-- All free reports can be pooled at the proposed median. -/
theorem pooled {J : Type*} {T : Finset J} {a : J → ℝ} (ha : ∀ j ∈ T, 0 ≤ a j) :
    Held S w z m (∑ j ∈ T, a j) ↔ ∃ b : J → E, ∀ y : E,
      loss S w z m + loss T a b m ≤ loss S w z y + loss T a b y := by
  constructor
  · intro h
    refine ⟨fun _ => m,fun y => ?_⟩
    have he : loss T a (fun _ => m) y = (∑ j ∈ T, a j)*‖y-m‖ := (sum_mul _ _ _).symm
    rw [he,show loss T a (fun _ => m) m = 0 by simp [loss],add_zero]
    exact h y
  rintro ⟨b,h⟩ y
  have ht : loss T a b y ≤ (∑ j ∈ T, a j)*‖y-m‖ + loss T a b m := by
    unfold loss
    rw [sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (travel y m (b j)) (ha j hj)
  linarith only [h y,ht]

def core (S : Finset I) (r : I → ℝ) := S.filter fun i => r i < 1

def loose (S : Finset I) (r : I → ℝ) := S.filter fun i => ¬ r i < 1

theorem core_data (hw : Data S w r) : Data (core S r) w r :=
  fun i hi => hw i (mem_filter.mp hi).1

theorem core_inside (S : Finset I) (r : I → ℝ) : Inside (core S r) r :=
  fun _ hi => (mem_filter.mp hi).2

theorem loose_pos (hw : Data S w r) (hB : 0 ≤ B) :
    0 ≤ B + ∑ i ∈ loose S r, w i :=
  add_nonneg hB (sum_nonneg fun i hi => (hw i (mem_filter.mp hi).1).1)

omit [InnerProductSpace ℝ E] in
theorem loss_split (S : Finset I) (w r : I → ℝ) (z : I → E) (m : E) :
    loss S w z m = loss (core S r) w z m + loss (loose S r) w z m :=
  (sum_filter_add_sum_filter_not S _ _).symm

theorem reduce_core (hw : Data S w r) (hD : 0 < D) (hu : ‖u‖ = 1) (hB : 0 ≤ B) :
    Reach S w r D B u ↔ Reach (core S r) w r D (B + ∑ i ∈ loose S r, w i) u := by
  rw [reach_iff hB,reach_iff (loose_pos hw hB)]
  constructor
  · rintro ⟨z,hz,h⟩
    refine ⟨z,fun i hi => hz i (mem_filter.mp hi).1,fun y => ?_⟩
    have ha (i) (hi : i ∈ loose S r) := (hw i (mem_filter.mp hi).1).1
    have ht : loss (loose S r) w z y ≤
        (∑ i ∈ loose S r, w i)*‖y-D • u‖ + loss (loose S r) w z (D • u) := by
      unfold loss
      rw [sum_mul,← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (travel y (D • u) _) (ha i hi)
    have he := h y
    rw [loss_split S w r,loss_split S w r z y] at he
    linarith only [he,ht]
  rintro ⟨z,hz,h⟩
  let f i := if r i < 1 then z i else D • u
  have hs (y : E) : loss S w f y =
      loss (core S r) w z y + (∑ i ∈ loose S r, w i)*‖y-D • u‖ := by
    rw [loss_split S w r,sum_mul]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [f,(mem_filter.mp hi).2]
    exact sum_congr rfl fun i hi => by simp [f,(mem_filter.mp hi).2]
  refine ⟨f,?_,fun y => ?_⟩
  · intro i hi
    unfold f
    split
    · rename_i he
      exact hz i (mem_filter.mpr ⟨hi,he⟩)
    rename_i he
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hD,hu,mul_one]
    exact le_mul_of_one_le_right hD.le (le_of_not_gt he)
  rw [hs,hs,sub_self,norm_zero,mul_zero]
  linarith only [h y]

end Spatial
