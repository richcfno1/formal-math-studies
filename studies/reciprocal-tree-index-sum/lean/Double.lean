import Bounds

namespace Gao

open SimpleGraph
open scoped Classical
noncomputable section

namespace Double

abbrev V (s : ℕ) := Bool × Option (Fin s)

def tree (s : ℕ) : SimpleGraph (V s) where
  Adj x y := (x.1=y.1 ∧ (Star.tree s).Adj x.2 y.2) ∨
    (x.1 ≠ y.1 ∧ x.2=none ∧ y.2=none)
  symm := ⟨by
    rintro x y (⟨e,h⟩|⟨d,a,b⟩)
    · exact Or.inl ⟨e.symm,h.symm⟩
    · exact Or.inr ⟨d.symm,b,a⟩⟩
  loopless := ⟨by simp⟩

variable {s : ℕ}

theorem connected (s : ℕ) : (tree s).Connected := by
  refine ((tree s).connected_iff_exists_forall_reachable).mpr ⟨(false,none),?_⟩
  have h (b : Bool) : (tree s).Reachable (false,none) (b,none) := by
    cases b
    · exact .rfl
    exact Adj.reachable (show (tree s).Adj _ _ from Or.inr ⟨by simp,rfl,rfl⟩)
  rintro ⟨b,_|x⟩
  · exact h b
  exact (h b).trans (Adj.reachable (show (tree s).Adj _ _ from Or.inl ⟨rfl,Star.edge x⟩))

def l (b : Bool) (x : Fin s) : V s := (b,some x)

theorem inj (b : Bool) : Function.Injective (@l s b) := by
  intro x y h
  simpa [l] using h

theorem center (b : Bool) : (tree s).neighborFinset (b,none) =
    insert (!b,none) (Finset.univ.image (l b)) := by
  ext ⟨c,_|y⟩ <;> rw [mem_neighborFinset] <;>
    cases b <;> cases c <;> simp [tree,l,Star.tree]

theorem side (b : Bool) (x : Fin s) :
    (tree s).neighborFinset (b,some x)={(b,none)} := by
  ext ⟨c,_|y⟩ <;> rw [mem_neighborFinset] <;> simp [tree,Star.tree,eq_comm]

theorem out (b : Bool) : (!b,none) ∉ (Finset.univ.image (@l s b)) := by simp [l]

theorem hubD (b : Bool) : (tree s).degree (b,none)=s+1 := by
  rw [← card_neighborFinset_eq_degree,center,Finset.card_insert_of_notMem (out _),
    Finset.card_image_of_injective _ (inj _)]
  simp

theorem tipD (b : Bool) (x : Fin s) : (tree s).degree (b,some x)=1 := by
  rw [← card_neighborFinset_eq_degree,side,Finset.card_singleton]

theorem card (s : ℕ) : Fintype.card (V s) = 2*s+2 := by
  simp [V]; omega

theorem isTree (s : ℕ) : (tree s).IsTree := by
  apply degreeTree (connected s)
  rw [card,Fintype.sum_prod_type]
  simp [Fintype.sum_option,hubD,tipD]
  omega

theorem degL (b : Bool) (x : Fin s) : (tree s).degree (l b x)=1 := tipD b x

theorem value {f : Weight} (h : Sym f) (s : ℕ) :
    ti f (tree s) = 2*s*f (s+1) 1 + f (s+1) (s+1) := by
  unfold ti
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option,center,Finset.sum_insert (out _),
    Finset.sum_image (inj _).injOn,side,Finset.sum_singleton,hubD,tipD,degL]
  simp [h 1 ((s:ℝ)+1)]
  ring

end Double

end
end Gao
