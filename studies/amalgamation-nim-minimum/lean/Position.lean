import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Lattice
import Mathlib.Tactic.Linarith

namespace Amalgamation
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

abbrev Pos := Multiset ℕ

def Valid (X : Pos) : Prop := ∀ x ∈ X, 0 < x
def put (a : ℕ) (X : Pos) := if a=0 then X else a ::ₘ X

inductive Move : Pos → Pos → Prop where
  | cut {a b : ℕ} {X : Pos} (h : b<a) : Move (a ::ₘ X) (put b X)
  | merge {a b : ℕ} {X : Pos} (p : 0<a) (q : 0<b) :
      Move (a ::ₘ b ::ₘ X) ((a+b) ::ₘ X)

def rank (X : Pos) := X.sum + X.card

variable {a b c d : ℕ} {X Y H J : Pos}

@[simp] theorem valid_cons : Valid (a ::ₘ X) ↔ 0<a ∧ Valid X := by simp [Valid]

theorem Move.smaller (h : Move H J) : rank J < rank H := by
  cases h with
  | cut t => unfold put; split <;> simp [rank] <;> omega
  | merge p q => simp [rank]; omega
theorem Move.card (h : Move H J) : J.card ≤ H.card := by
  cases h with
  | cut t => unfold put; split <;> simp
  | merge p q => simp
theorem Move.valid (h : Move H J) (e : Valid H) : Valid J := by
  cases h with
  | cut t => unfold put; split <;> simp_all; omega
  | merge p q => simp_all

def N (H : Pos) : Prop := ∃ J : Pos, ∃ _h : Move H J, ¬ N J
termination_by rank H
decreasing_by exact Move.smaller (by assumption)
def P (H : Pos) := ¬N H

theorem win_iff : N H ↔ ∃ J, Move H J ∧ P J := by
  rw [N]
  simp only [P,exists_prop]
theorem lose_iff : P H ↔ ∀ J, Move H J → N J := by
  rw [P,win_iff]
  simp [P]

def four (a b c d : ℕ) : Pos :=
  replicate a 1 + replicate b 2 + replicate c 3 + replicate d 4
def Premise (a b c d : ℕ) : Prop :=
  (a+c)%2 = 0 ∧ (a%2 = 1 ∨ b%2 = 1 ∨ c%2 = 1 ∨ d%2 = 1)
def Conjecture10 : Prop := ∀ a b c d : ℕ, Premise a b c d → N (four a b c d)

theorem weight : (four a b c d).sum = a + 2*b + 3*c + 4*d := by
  simp [four,Nat.mul_comm]
theorem heaps : (four a b c d).card = a+b+c+d := by simp [four]
theorem four_valid : Valid (four a b c d) := by
  intro x hx
  simp [four,Multiset.mem_replicate] at hx
  omega

end
end Amalgamation
