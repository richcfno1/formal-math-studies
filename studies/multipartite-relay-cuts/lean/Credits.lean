import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Each resource can divide its capacity between its two endpoints. -/
noncomputable section
namespace Relay
open Finset
open scoped Classical

structure Pool (I T : Type) where
  left : T → I
  right : T → I
  cost : T → ℝ
  pos : ∀ t, 0 ≤ cost t

variable {I T : Type} (P : Pool I T)

def credit (t : T) (x : ℝ) (i : I) :=
  (if P.left t = i then x else 0) + (if P.right t = i then P.cost t-x else 0)

def capacity (t : T) (U : Finset I) :=
  if P.left t ∈ U ∨ P.right t ∈ U then P.cost t else 0

def need (d : I → ℝ) (U : Finset I) := ∑ i ∈ U, d i
def supply (E : Finset T) (U : Finset I) := ∑ t ∈ E, capacity P t U

def Hall (E : Finset T) (d : I → ℝ) := ∀ U, need d U ≤ supply P E U

def Covers (E : Finset T) (d : I → ℝ) (x : T → ℝ) :=
  (∀ t ∈ E, 0 ≤ x t ∧ x t ≤ P.cost t) ∧ ∀ i, d i ≤ ∑ t ∈ E, credit P t (x t) i

theorem credit_sum (t : T) (x : ℝ) (U : Finset I) :
    (∑ i ∈ U, credit P t x i) =
    (if P.left t ∈ U then x else 0) + (if P.right t ∈ U then P.cost t-x else 0) := by
  simp [credit,sum_add_distrib]

theorem credit_bound {t : T} {x : ℝ} (hx : 0 ≤ x ∧ x ≤ P.cost t) (U : Finset I) :
    (∑ i ∈ U, credit P t x i) ≤ capacity P t U := by
  rw [credit_sum]
  by_cases h : P.left t ∈ U <;> by_cases g : P.right t ∈ U <;>
    simp [capacity,h,g,hx.1,hx.2]

theorem necessary {E : Finset T} {d : I → ℝ} {x : T → ℝ} (h : Covers P E d x) :
    Hall P E d := by
  intro U
  calc
    _ ≤ ∑ i ∈ U, ∑ t ∈ E, credit P t (x t) i := sum_le_sum fun i _ => h.2 i
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun t ht => credit_bound P (h.1 _ ht) U

theorem submodular (E : Finset T) (U V : Finset I) :
    supply P E (U ∪ V) + supply P E (U ∩ V) ≤ supply P E U + supply P E V := by
  unfold supply
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  by_cases h1 : P.left t ∈ U <;> by_cases h2 : P.left t ∈ V <;>
    by_cases h3 : P.right t ∈ U <;> by_cases h4 : P.right t ∈ V <;>
      simp [capacity,h1,h2,h3,h4,P.pos]

def gap (E : Finset T) (d : I → ℝ) (U : Finset I) := need d U - supply P E U

theorem supermodular (E : Finset T) (d : I → ℝ) (U V : Finset I) :
    gap P E d U + gap P E d V ≤ gap P E d (U ∪ V) + gap P E d (U ∩ V) := by
  have e : need d (U ∪ V) + need d (U ∩ V) = need d U + need d V :=
    sum_union_inter
  unfold gap
  linarith [submodular P E U V]

theorem after {E : Finset T} {d : I → ℝ} {t : T} (ht : t ∉ E)
    (h : Hall P (insert t E) d) (U : Finset I) :
    gap P E d U ≤ capacity P t U := by
  have e := h U
  rw [supply,sum_insert ht] at e
  exact sub_le_iff_le_add.mpr e

end Relay
