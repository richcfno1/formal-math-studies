import Forcing

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false
open Node
variable {t r : ℕ}

theorem every_tip (x : Node t r) (m : x ∈ marks t r) : hasTip (forest t r) x := by
  cases x with
  | p i =>
    refine ⟨q i, Or.inl ⟨⟨by simp,rfl⟩,trivial⟩,?_⟩
    intro y e
    exact (atQ i).2 y (subforest _ _ e)
  | a j =>
    refine ⟨b j, Or.inl ⟨⟨by simp,rfl⟩,trivial⟩,?_⟩
    intro y
    cases y <;> simp [forest,child,retained,up,eq_comm]
  | s j =>
    refine ⟨u j, Or.inl ⟨⟨by simp,rfl⟩,trivial⟩,?_⟩
    intro y e
    exact (atU j).2 y (subforest _ _ e)
  | _ => simp [red] at m

theorem components (ht : 1 ≤ t) (r : ℕ) : template (forest t r) (marks t r) := by
  have cross : crosses (forest t r) (marks t r) := by
    intro x y e
    rcases e with ⟨⟨nx,rfl⟩,_⟩ | ⟨⟨ny,rfl⟩,_⟩
    · cases x <;> simp [up,red] at *
    · cases y <;> simp [up,red] at *
  have slim' {x a b : Node t r} (m : middle (family t r) x a b)
      (hx : x ∈ marks t r) {y} (e : (forest t r).Adj x y) : ∃ z, middle (forest t r) x y z := by
    obtain ⟨ea,eb,_⟩ := two_force m (subforest _ _) (red_pair ht r) hx
    rcases m.2.2.2 _ (subforest _ _ e) with rfl|rfl
    · exact ⟨_,m.1,ea,eb,fun _ a => m.2.2.2 _ (subforest _ _ a)⟩
    · exact ⟨_,m.1.symm,eb,ea,fun _ a => (m.2.2.2 _ (subforest _ _ a)).symm⟩
  refine ⟨red_pair ht r,cross,?_,?_⟩
  · intro x m y e n
    cases x with
    | p i => exact slim' (atP i) m e
    | a j => exact slim' (atA j) m e
    | s j =>
      have casesY : y = u j ∨ y = v j := by
        cases y <;> simp [forest,child,retained,up,eq_comm] at e ⊢ <;> exact e
      exfalso
      apply n
      refine ⟨e.symm,fun z a => ?_⟩
      rcases casesY with rfl|rfl
      · exact (atU j).2 _ (subforest _ _ a)
      · exact (atV j).2 _ (subforest _ _ a)
    | _ => simp [red] at m
  · intro y ny x z a _ nx _
    exact (nx (every_tip x ((cross a.symm).mpr ny))).elim

theorem forest_value (ht : 1 ≤ t) (r : ℕ) :
    gamma (forest t r) = t + 2*r := by
  rw [template_opt (components ht r),size_split]
  simp [bit,red]
  omega

end Certified
