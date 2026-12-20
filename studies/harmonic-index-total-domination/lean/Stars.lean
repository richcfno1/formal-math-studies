import Correction

namespace Harmonic

open SimpleGraph
open scoped Classical

theorem degreeTree {V : Type} [Fintype V] {G : SimpleGraph V} (p : G.Connected)
    (d : (∑ x, G.degree x)+2=2*Fintype.card V) : G.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨p,?_⟩
  rw [G.sum_degrees_eq_twice_card_edges,edgeFinset_card] at d
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

namespace Star

abbrev V (s : ℕ) := Option (Fin s)

def tree (s : ℕ) : SimpleGraph (V s) where
  Adj x y := (x=none ∧ y ≠ none) ∨ (y=none ∧ x ≠ none)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by simp⟩

variable {s : ℕ}

theorem edge (x : Fin s) : (tree s).Adj none (some x) := Or.inl ⟨rfl,by simp⟩

theorem center (s : ℕ) : (tree s).neighborFinset none=Finset.univ.image some := by
  ext (_|x) <;> rw [mem_neighborFinset] <;> simp [tree]

theorem leaf (x : Fin s) : (tree s).neighborFinset (some x)={none} := by
  ext (_|y) <;> rw [mem_neighborFinset] <;> simp [tree]

theorem centerD (s : ℕ) : (tree s).degree none=s := by
  rw [← card_neighborFinset_eq_degree,center,Finset.card_image_of_injective _ (Option.some_injective _)]
  simp

theorem leafD (x : Fin s) : (tree s).degree (some x)=1 := by
  rw [← card_neighborFinset_eq_degree,leaf,Finset.card_singleton]

theorem connected (s : ℕ) : (tree s).Connected := by
  refine ((tree s).connected_iff_exists_forall_reachable).mpr ⟨none,?_⟩
  rintro (_|x)
  · exact .rfl
  exact (edge x).reachable

theorem isTree (s : ℕ) : (tree s).IsTree := by
  refine degreeTree (connected s) ?_
  rw [Fintype.sum_option]
  simp [V,centerD,leafD]
  omega

theorem number (p : 1 ≤ s) : Minimum (tree s) 2 := by
  refine ⟨⟨{none,some ⟨0,p⟩},?_,by simp⟩,fun _ h => two (connected _) h⟩
  rintro (_|x)
  · exact ⟨_,by simp,(edge ⟨0,p⟩)⟩
  exact ⟨_,by simp,(edge x).symm⟩

theorem value (s : ℕ) : index (tree s)=2*(s:ℚ)/(s+1) := by
  unfold index
  rw [Fintype.sum_option,center,Finset.sum_image ((Option.some_injective _).injOn)]
  simp [leaf,centerD,leafD]
  ring

theorem exactGap (p : 1 ≤ s) :
    proposed (Fintype.card (V s)) 2-index (tree s)=7/12-3/((s:ℚ)*(s+1)) := by
  have z : 0 < (s:ℚ) := by exact_mod_cast p
  rw [value]
  simp [V,proposed]
  ring_nf
  field_simp
  ring

end Star
end Harmonic
