import Family

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false
open Node
variable {t r : ℕ}

theorem tree (t r : ℕ) : (family t r).IsTree := by
  let T := family t r
  have edge {x : Node t r} (n : x ≠ o) : T.Adj x (up x) := Or.inl ⟨n,rfl⟩
  have step {x : Node t r} (n : x ≠ o) (p : T.Reachable (up x) o) : T.Reachable x o :=
    (edge n).reachable.trans p
  have reach : ∀ x, T.Reachable x o := by
    intro x
    cases x <;> repeat' first | exact Reachable.refl _ | apply step (by simp [up])
  let : Nonempty (Node t r) := ⟨o⟩
  have con : T.Connected := ⟨fun x y => (reach x).trans (reach y).symm⟩
  have sub : T.edgeFinset ⊆ (univ.erase o).image (fun x => s(x,up x)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have adj : T.Adj x y := mem_edgeFinset.mp he
      rcases adj with ⟨n,rfl⟩|⟨n,rfl⟩
      · exact mem_image.mpr ⟨x,mem_erase.mpr ⟨n,mem_univ _⟩,rfl⟩
      · exact mem_image.mpr ⟨y,mem_erase.mpr ⟨n,mem_univ _⟩,Sym2.eq_swap⟩
  have size := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_univ _),card_univ] at size
  have es : #T.edgeFinset = Fintype.card T.edgeSet := by simp [edgeFinset]
  change T.IsTree
  rw [isTree_iff_connected_and_card]
  refine ⟨con,le_antisymm ?_ con.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  have := order t r
  omega

theorem subforest (t r : ℕ) : forest t r ≤ family t r := by
  intro x y a
  exact a.imp And.left And.left

theorem spanning (t r : ℕ) : (forest t r).IsAcyclic :=
  (tree t r).isAcyclic.anti (subforest t r)

end Certified
