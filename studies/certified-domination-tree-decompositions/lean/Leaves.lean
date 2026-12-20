import Tree

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false
open Node
variable {t r : ℕ}

theorem atQ (i : Fin t) : leaf (family t r) (q i) (p i) := by
  refine ⟨Or.inl ⟨by simp,rfl⟩,?_⟩
  intro x
  cases x <;> simp [family,child,up,eq_comm]

theorem atU (j : Fin r) : leaf (family t r) (u j) (s j) := by
  refine ⟨Or.inl ⟨by simp,rfl⟩,?_⟩
  intro x
  cases x <;> simp [family,child,up,eq_comm]

theorem atV (j : Fin r) : leaf (family t r) (v j) (s j) := by
  refine ⟨Or.inl ⟨by simp,rfl⟩,?_⟩
  intro x
  cases x <;> simp [family,child,up,eq_comm]

theorem atP (i : Fin t) : middle (family t r) (p i) o (q i) := by
  refine ⟨by simp,Or.inl ⟨by simp,rfl⟩,Or.inr ⟨by simp,rfl⟩,?_⟩
  intro x
  cases x <;> simp [family,child,up,eq_comm]

theorem atA (j : Fin r) : middle (family t r) (a j) o (b j) := by
  refine ⟨by simp,Or.inl ⟨by simp,rfl⟩,Or.inr ⟨by simp,rfl⟩,?_⟩
  intro x
  cases x <;> simp [family,child,up,eq_comm]

theorem atB (j : Fin r) : middle (family t r) (b j) (a j) (s j) := by
  refine ⟨by simp,Or.inl ⟨by simp,rfl⟩,Or.inr ⟨by simp,rfl⟩,?_⟩
  intro x
  cases x <;> simp [family,child,up,eq_comm]

theorem red_pair (ht : 1 ≤ t) (r : ℕ) : pairing (forest t r) (marks t r) := by
  have po (i : Fin t) : (forest t r).Adj (p i) o :=
    Or.inl ⟨⟨by simp,rfl⟩,trivial⟩
  have qp (i : Fin t) : (forest t r).Adj (q i) (p i) :=
    Or.inl ⟨⟨by simp,rfl⟩,trivial⟩
  have ao (j : Fin r) : (forest t r).Adj (a j) o :=
    Or.inl ⟨⟨by simp,rfl⟩,trivial⟩
  have ba (j : Fin r) : (forest t r).Adj (b j) (a j) :=
    Or.inl ⟨⟨by simp,rfl⟩,trivial⟩
  have us (j : Fin r) : (forest t r).Adj (u j) (s j) :=
    Or.inl ⟨⟨by simp,rfl⟩,trivial⟩
  have vs (j : Fin r) : (forest t r).Adj (v j) (s j) :=
    Or.inl ⟨⟨by simp,rfl⟩,trivial⟩
  constructor
  · intro x hx
    cases x <;> simp [red] at hx
    · exact ⟨_,by simp [red],(po ⟨0,ht⟩).symm⟩
    · exact ⟨_,by simp [red],qp _⟩
    · exact ⟨_,by simp [red],ba _⟩
    · exact ⟨_,by simp [red],us _⟩
    · exact ⟨_,by simp [red],vs _⟩
  intro x hx
  cases x <;> simp [red] at hx
  · exact ⟨_,_,by simp,po _,(qp _).symm,by simp [red],by simp [red]⟩
  · exact ⟨_,_,by simp,ao _,(ba _).symm,by simp [red],by simp [red]⟩
  · exact ⟨_,_,by simp,(us _).symm,(vs _).symm,by simp [red],by simp [red]⟩

end Certified
