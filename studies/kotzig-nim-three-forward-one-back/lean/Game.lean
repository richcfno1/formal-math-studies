import Machine
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace Backward
open Finset
noncomputable section
open scoped Classical

variable {n m a b k d : ℕ} {w v : List Bool}

/-- Locations are numbered clockwise. The set U consists of the unvisited locations. -/
def Legal (n a b i : ℕ) (U : Finset ℕ) (j : ℕ) : Prop :=
  j ∈ U ∧ (j = (i+a)%n ∨ j = (i+b)%n)

def Lost (n a b i : ℕ) (U : Finset ℕ) : Prop :=
  ∀ j, Legal n a b i U j → ¬ Lost n a b j (U.erase j)
termination_by U.card
decreasing_by exact card_erase_lt_of_mem (show Legal _ _ _ _ _ _ by assumption).1

/-- Vertex zero is already occupied at the outset. -/
def Gamma (a b n : ℕ) : Prop := Lost n a b 0 ((range n).erase 0)

def grundy (n a b i : ℕ) (U : Finset ℕ) : ℕ :=
  mex (if _h : (i+a)%n ∈ U then grundy n a b ((i+a)%n) (U.erase ((i+a)%n)) else 3)
      (if _h : (i+b)%n ∈ U then grundy n a b ((i+b)%n) (U.erase ((i+b)%n)) else 3)
termination_by U.card
decreasing_by all_goals exact card_erase_lt_of_mem (by assumption)

variable {i j : ℕ} {U : Finset ℕ}

def value (n a b : ℕ) (U : Finset ℕ) (j : ℕ) : ℕ :=
  if j ∈ U then grundy n a b j (U.erase j) else 3

theorem rec_rule :
    grundy n a b i U = mex (value n a b U ((i+a)%n)) (value n a b U ((i+b)%n)) := by
  rw [grundy]
  simp only [value,dite_eq_ite]

theorem mex_spec (x y : ℕ) :
    mex x y < 3 ∧ mex x y ≠ x ∧ mex x y ≠ y ∧
    (∀ t, t < mex x y → t=x ∨ t=y) := by
  unfold mex
  simp only [Bool.or_eq_true,beq_iff_eq]
  split <;> [split;skip] <;> refine ⟨by omega,by omega,by omega,?_⟩ <;> intro t ht <;> omega

theorem grundy_spec (n a b i : ℕ) (U : Finset ℕ) :
    grundy n a b i U < 3 ∧
    (∀ j, Legal n a b i U j → grundy n a b i U ≠ grundy n a b j (U.erase j)) ∧
    (∀ t, t < grundy n a b i U →
      ∃ j, Legal n a b i U j ∧ t = grundy n a b j (U.erase j)) := by
  rw [rec_rule]
  obtain ⟨h,ha,hb,d⟩ := mex_spec (value n a b U ((i+a)%n)) (value n a b U ((i+b)%n))
  refine ⟨h,?_,?_⟩
  · rintro _ ⟨hmem,rfl|rfl⟩
    · exact (ha ∘ fun z => z.trans (ite_eq_left hmem).symm)
    · exact (hb ∘ fun z => z.trans (ite_eq_left hmem).symm)
  · intro t ht
    have small := Nat.lt_trans ht h
    rcases d t ht with he | he
    · unfold value at he
      split at he
      · exact ⟨_,⟨by assumption,Or.inl rfl⟩,he⟩
      · omega
    · unfold value at he
      split at he
      · exact ⟨_,⟨by assumption,Or.inr rfl⟩,he⟩
      · omega

theorem zero_iff : Lost n a b i U ↔ grundy n a b i U = 0 := by
  induction U using strongInductionOn generalizing i with
  | _ U ih =>
    have h := grundy_spec n a b i U
    rw [Lost]
    constructor
    · intro no
      by_contra e
      obtain ⟨j,hj,eq⟩ := h.2.2 0 (by omega)
      exact no j hj ((ih _ (erase_ssubset hj.1)).mpr eq.symm)
    · intro e j hj l
      exact h.2.1 j hj (e.trans ((ih _ (erase_ssubset hj.1)).mp l).symm)

end
end Backward
