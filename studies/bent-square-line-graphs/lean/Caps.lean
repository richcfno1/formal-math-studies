import Strips

/-! The second biclique shares just the final marked vertex.
If u is true the mark belongs to the part of size three. -/
namespace Squares
namespace Model

theorem Same.opposite {G : Graph} {D : Type} {M : Model G D} {x y p q : G.V}
    (a : M.Same x y) (b : x ≠ y) (c : G.adj x p) (d : G.adj x q)
    (e : G.adj y p) (f : G.adj y q) : M.Same p q := by
  by_contra j
  have u := turn j (y := x) (by rwa [G.symm]) (by rwa [G.symm])
  have v := turn j (y := y) (by rwa [G.symm]) (by rwa [G.symm])
  have w := M.unique x y
  have h := M.orient x p
  have l := M.orient p x
  have m := M.orient p y
  have n := M.orient y p
  unfold Same at a
  unfold Turn at u v
  grind

end Model

namespace Mark
variable (S : Mark) (u : Bool)

def other (u : Bool) (i : Fin 4) : Bool := i == 2 || i == 3 || (!u && i == 1)

def capAdj : S.G.V ⊕ Fin 4 → S.G.V ⊕ Fin 4 → Bool
  | .inl x, .inl y => S.G.adj x y
  | .inl x, .inr i | .inr i, .inl x => other u i && @decide (x = S.root) (S.eq _ _)
  | .inr i, .inr j => other u i != other u j

abbrev cap : Graph where
  V := S.G.V ⊕ Fin 4
  finite := inferInstanceAs (Fintype (S.G.V ⊕ Fin 4))
  adj := S.capAdj u
  symm := by
    rintro (x|i) (y|j)
    · exact S.G.symm x y
    · rfl
    · rfl
    · change (other u i != other u j) = (other u j != other u i)
      revert i j
      cases u <;> decide
  loopless := by
    rintro (x|i)
    · exact S.G.loopless x
    · simp [capAdj]

def inside : Induced S.G (S.cap u) := ⟨Sum.inl,Sum.inl_injective,fun _ _ => rfl⟩

theorem proper : ¬Function.Surjective (S.inside u).f := by
  intro h
  obtain ⟨_,e⟩ := h (.inr 0)
  cases e

theorem tied {D : Type} (M : Model (S.cap u) D) :
    M.Same (.inl S.root) (.inr 0) := by
  have edge (i : Fin 4) (e : other u i) :
      (S.cap u).adj (.inl S.root) (.inr i) := by simp [capAdj,e]
  cases u
  · exact Model.fork (p := .inr 1) (q := .inr 2) (r := .inr 3)
      (by simp) (by simp) (by simp) (edge 1 rfl) (edge 2 rfl) (edge 3 rfl) rfl rfl rfl
  · have j : M.Same (.inr 2) (.inr 3) :=
      Model.fork (p := .inl S.root) (q := .inr 0) (r := .inr 1) (by simp) (by simp)
        (by simp) (by rw [(S.cap true).symm]; exact edge 2 rfl) rfl rfl
        (by rw [(S.cap true).symm]; exact edge 3 rfl) rfl rfl
    exact j.opposite (by simp)
      (by rw [(S.cap true).symm]; exact edge 2 rfl) rfl
      (by rw [(S.cap true).symm]; exact edge 3 rfl) rfl

theorem cap_size : Fintype.card (S.cap u).V = Fintype.card S.G.V + 4 := by
  change Fintype.card (S.G.V ⊕ Fin 4) = _
  rw [Fintype.card_sum,Fintype.card_fin]

theorem not_line (a : S.Active) : ¬Line (S.cap u) := by
  intro p
  obtain ⟨D,_,⟨M⟩⟩ := p.model
  obtain ⟨x,y,e⟩ := a (M.pull (S.inside u))
  have t : M.Turn (.inl x) (.inl S.root) (.inl y) := e
  have h (x) : (S.cap u).adj (.inl x) (.inr 0) = false := by cases u <;> rfl
  exact t.separate (h x) (h y) (S.tied u M)

end Mark

theorem obstruction (s u : Bool) (ts : List Bool) :
    ¬Line ((strip s ts).cap u) :=
  Mark.not_line _ _ (strip_active _ _)

theorem bent (s u : Bool) (ts : List Bool) (a : ¬Straight ts) :
    ¬Forbidden ((strip s ts).cap u) := by
  intro f
  exact a ((classification s ts).mp (f.2 _ ((strip s ts).inside u) ((strip s ts).proper u)))

end Squares
