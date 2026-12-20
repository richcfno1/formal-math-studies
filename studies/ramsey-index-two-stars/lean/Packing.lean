import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases

/-! Packing the layer sizes 1,...,k into the four color-component bins. -/
namespace Galaxy

def tri (k : ℕ) := (k+1).choose 2

theorem tri_zero : tri 0 = 0 := rfl

theorem tri_step (k : ℕ) : tri (k+1) = tri k + (k+1) := by
  rw [tri,tri,Nat.choose_succ_succ,Nat.choose_one_right,add_comm]

theorem tri_formula (k : ℕ) : 2 * tri k = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tri_step,mul_add,ih]; ring

theorem tri_mono : StrictMono tri := by
  exact strictMono_nat_of_lt_succ (fun k => by rw [tri_step]; omega)

/-- Unused capacity is allowed at the empty prefix. Each step places one star. -/
inductive Pure : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | zero {a b c d} : Pure 0 a b c d
  | A {k a b c d} : Pure k a b c d → Pure (k+1) (a+(k+1)) b c d
  | B {k a b c d} : Pure k a b c d → Pure (k+1) a (b+(k+1)) c d
  | C {k a b c d} : Pure k a b c d → Pure (k+1) a b (c+(k+1)) d
  | D {k a b c d} : Pure k a b c d → Pure (k+1) a b c (d+(k+1))

variable {k a b c d : ℕ}
theorem Pure.ab (h : Pure k a b c d) : Pure k b a c d := by
  induction h with
  | zero => exact .zero
  | A _ ih => exact .B ih
  | B _ ih => exact .A ih
  | C _ ih => exact .C ih
  | D _ ih => exact .D ih

theorem Pure.bc (h : Pure k a b c d) : Pure k a c b d := by
  induction h with
  | zero => exact .zero
  | A _ ih => exact .A ih
  | B _ ih => exact .C ih
  | C _ ih => exact .B ih
  | D _ ih => exact .D ih

theorem Pure.cd (h : Pure k a b c d) : Pure k a b d c := by
  induction h with
  | zero => exact .zero
  | A _ ih => exact .A ih
  | B _ ih => exact .B ih
  | C _ ih => exact .D ih
  | D _ ih => exact .C ih

def Front (k : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop) :=
  ∀ {a b c d : ℕ}, a ≤ b → b ≤ c → c ≤ d → a+b+c+d = tri k+1 →
    ¬ Pure k a b c d → P a b c d

/-- If the largest bin holds layer k+1, remove that layer and reinsert
the reduced bin in the sorted list. -/
theorem descent {P : ℕ → ℕ → ℕ → ℕ → Prop} (f : Front k P)
    (s : a ≤ b) (t : b ≤ c) (_u : c ≤ d) (e : a+b+c+d = tri (k+1)+1)
    (h : ¬ Pure (k+1) a b c d) :
    d < k+1 ∨
    (k+1 ≤ d ∧ ((d-(k+1) ≤ a ∧ P (d-(k+1)) a b c) ∨
      (a ≤ d-(k+1) ∧ d-(k+1) ≤ b ∧ P a (d-(k+1)) b c) ∨
      (b ≤ d-(k+1) ∧ d-(k+1) ≤ c ∧ P a b (d-(k+1)) c) ∨
      (c ≤ d-(k+1) ∧ P a b c (d-(k+1))))) := by
  rw [tri_step] at e
  rcases lt_or_ge d (k+1) with r|r
  · exact Or.inl r
  have n : ¬ Pure k a b c (d-(k+1)) := fun p => h (by simpa [Nat.sub_add_cancel r] using p.D)
  refine Or.inr ⟨r,?_⟩
  by_cases i : d-(k+1) ≤ a
  · exact Or.inl ⟨i,f i s t (by omega) (fun p => n p.ab.bc.cd)⟩
  by_cases j : d-(k+1) ≤ b
  · exact Or.inr (Or.inl ⟨by omega,j,f (by omega) j t (by omega) (fun p => n p.bc.cd)⟩)
  by_cases l : d-(k+1) ≤ c
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,l,f s (by omega) l (by omega) (fun p => n p.cd)⟩))
  exact Or.inr (Or.inr (Or.inr ⟨by omega,f s t (by omega) (by omega) n⟩))

end Galaxy
