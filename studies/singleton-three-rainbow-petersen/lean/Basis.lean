import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Singleton

abbrev Ink := Fin 4
abbrev Row := Fin 6 → Ink
abbrev Word := ℤ → Ink

def mass (x : Ink) : ℕ := if x=0 then 0 else 1

def covered (x a b c : Ink) := x ≠ 0 ∨
  ((a=1 ∨ b=1 ∨ c=1) ∧ (a=2 ∨ b=2 ∨ c=2) ∧ (a=3 ∨ b=3 ∨ c=3))

instance (x a b c : Ink) : Decidable (covered x a b c) := by unfold covered; infer_instance

def Period (k : ℕ) (x : Word) := ∀ i, x (i+6*k)=x i

def Dominating (k : ℕ) (u v : Word) :=
  Period k u ∧ Period k v ∧ ∀ i,
    covered (u i) (u (i-1)) (u (i+1)) (v i) ∧ covered (v i) (v (i-k)) (v (i+k)) (u i)

def weight (k : ℕ) (u v : Word) :=
  ∑ i ∈ Finset.range (6*k), (mass (u i)+mass (v i))

def Attains (k m : ℕ) := ∃ u v, Dominating k u v ∧ weight k u v=m

def Minimum (k m : ℕ) := Attains k m ∧ ∀ r, Attains k r → m ≤ r

def Conjecture1 := ∀ k : ℕ, k%6=3 → ∃ m, Minimum k m ∧ 6*k+3 ≤ m ∧ m ≤ 6*k+6

def rot (u : Row) : Row := ![u 1,u 2,u 3,u 4,u 5,u 0]

def rev (u : Row) : Row := ![u 5,u 0,u 1,u 2,u 3,u 4]

def total (u : Row) := mass (u 0)+mass (u 1)+mass (u 2)+mass (u 3)+mass (u 4)+mass (u 5)

structure Col where
  x : Row
  y : Row

def turn (c : Col) : Col := ⟨rot c.x,rot c.y⟩

def cost (c : Col) := total c.x+total c.y

def inside (c : Col) := ∀ j, covered (c.y j) (rev c.y j) (rot c.y j) (c.x j)

def outside (a : Row) (c : Col) (b : Row) := ∀ j, covered (c.x j) (a j) (b j) (c.y j)

def okay (a c b : Col) := inside c ∧ outside a.x c b.x

def Twist (k : ℕ) (F : ℤ → Col) := ∀ i, F (i+k)=turn (F i)

def Legal (k : ℕ) (F : ℤ → Col) := Twist k F ∧ ∀ i, okay (F (i-1)) (F i) (F (i+1))

instance (a c b : Col) : Decidable (okay a c b) := by
  unfold okay inside outside
  infer_instance

theorem rot_total (u : Row) : total (rot u)=total u := by
  change mass (u 1)+mass (u 2)+mass (u 3)+mass (u 4)+mass (u 5)+mass (u 0)=_
  unfold total
  omega

theorem turn_cost (c : Col) : cost (turn c)=cost c := by simp [cost,turn,rot_total]

theorem six (c : Col) : turn (turn (turn (turn (turn (turn c)))))=c := by
  have h (u : Row) : rot (rot (rot (rot (rot (rot u)))))=u := by funext j; fin_cases j <;> rfl
  simp [turn,h]

theorem rev_rot (u : Row) : rev (rot u)=u := by funext j; fin_cases j <;> rfl
theorem rot_rev (u : Row) : rot (rev u)=u := by funext j; fin_cases j <;> rfl

theorem turn_ok (a c b : Col) : okay (turn a) (turn c) (turn b) ↔ okay a c b := by
  have A : inside (turn c) ↔ inside c := by
    constructor <;> intro h j <;> fin_cases j
    · exact h 5
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    · exact h 4
    · exact h 1
    · exact h 2
    · exact h 3
    · exact h 4
    · exact h 5
    · exact h 0
  unfold okay
  rw [A]
  refine and_congr_right' ?_
  constructor <;> intro h j <;> fin_cases j
  · exact h 5
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 0

end Singleton
