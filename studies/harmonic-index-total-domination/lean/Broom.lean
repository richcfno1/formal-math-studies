import Stars
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Harmonic
namespace Broom

open SimpleGraph
open scoped Classical

abbrev V (s : ℕ) := Fin s ⊕ Fin 5

def tree (s : ℕ) : SimpleGraph (V s) where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr y => y=0
    | .inr x, .inl _ => x=0
    | .inr x, .inr y => x.val+1=y.val ∨ y.val+1=x.val
  symm := ⟨by rintro (x|x) (y|y) h <;> simp_all [or_comm]⟩
  loopless := ⟨by rintro (x|x) <;> simp⟩

variable {s : ℕ}

abbrev pt (i : Fin 5) : V s := .inr i

theorem edge (x : Fin s) : (tree s).Adj (pt 0) (.inl x) := rfl

theorem connected (s : ℕ) : (tree s).Connected := by
  refine ((tree s).connected_iff_exists_forall_reachable).mpr ⟨pt 0,?_⟩
  rintro (x|i)
  · exact (edge x).reachable
  have a : (tree s).Adj (pt 0) (pt 1) := Or.inl rfl
  have b : (tree s).Adj (pt 1) (pt 2) := Or.inl rfl
  have c : (tree s).Adj (pt 2) (pt 3) := Or.inl rfl
  have d : (tree s).Adj (pt 3) (pt 4) := Or.inl rfl
  fin_cases i
  · exact .rfl
  · exact a.reachable
  · exact a.reachable.trans b.reachable
  · exact a.reachable.trans (b.reachable.trans c.reachable)
  exact a.reachable.trans (b.reachable.trans (c.reachable.trans d.reachable))

theorem leaf (x : Fin s) : (tree s).neighborFinset (.inl x)={pt 0} := by
  ext (y|i) <;> rw [mem_neighborFinset] <;> simp [tree,pt]

theorem leafD (x : Fin s) : (tree s).degree (.inl x)=1 := by
  rw [← card_neighborFinset_eq_degree,leaf,Finset.card_singleton]

theorem n0 (s : ℕ) : (tree s).neighborFinset (pt 0)=
    insert (pt 1) (Finset.univ.map Function.Embedding.inl) := by
  ext (y|i) <;> rw [mem_neighborFinset]
  · simp [tree,pt]
  fin_cases i <;> simp [tree,pt]

theorem d0 (s : ℕ) : (tree s).degree (pt 0)=s+1 := by
  rw [← card_neighborFinset_eq_degree,n0,Finset.card_insert_of_notMem (by simp [pt])]
  simp

theorem n1 (s : ℕ) : (tree s).neighborFinset (pt 1)={pt 0,pt 2} := by
  ext (y|j) <;> rw [mem_neighborFinset]
  · simp [tree,pt]
  fin_cases j <;> simp [tree,pt]

theorem d1 (s : ℕ) : (tree s).degree (pt 1)=2 := by
  rw [← card_neighborFinset_eq_degree,n1]
  simp [pt]

theorem n2 (s : ℕ) : (tree s).neighborFinset (pt 2)={pt 1,pt 3} := by
  ext (y|j) <;> rw [mem_neighborFinset]
  · simp [tree,pt]
  fin_cases j <;> simp [tree,pt]

theorem d2 (s : ℕ) : (tree s).degree (pt 2)=2 := by
  rw [← card_neighborFinset_eq_degree,n2]
  simp [pt]

theorem n3 (s : ℕ) : (tree s).neighborFinset (pt 3)={pt 2,pt 4} := by
  ext (y|j) <;> rw [mem_neighborFinset]
  · simp [tree,pt]
  fin_cases j <;> simp [tree,pt]

theorem d3 (s : ℕ) : (tree s).degree (pt 3)=2 := by
  rw [← card_neighborFinset_eq_degree,n3]
  simp [pt]

theorem n4 (s : ℕ) : (tree s).neighborFinset (pt 4)={pt 3} := by
  ext (y|j) <;> rw [mem_neighborFinset]
  · simp [tree,pt]
  fin_cases j <;> simp [tree,pt]

theorem d4 (s : ℕ) : (tree s).degree (pt 4)=1 := by
  rw [← card_neighborFinset_eq_degree,n4]
  simp [pt]

theorem isTree (s : ℕ) : (tree s).IsTree := by
  refine degreeTree (connected s) ?_
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin s, (tree s).degree (.inl i))+(∑ i : Fin 5, (tree s).degree (pt i))+2=_
  simp [V,Fin.sum_univ_succ,leafD,d0,d1,d2,d3,d4]
  omega

end Broom
end Harmonic
