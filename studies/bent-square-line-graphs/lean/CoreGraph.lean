import Witness

/-! There is a smaller obstruction even after removing the vertex
opposite the bent joint in the middle square. -/
namespace Squares

theorem extra_edge {G : Graph} {D : Type} {M : Model G D} {x y a b c r : G.V}
    (i : M.Turn x y a) (j : M.Turn x y b) (k : M.Turn x y c)
    (u : a ≠ b) (v : G.adj a r) (w : G.adj b r) : G.adj c r := by
  have e := (M.adj a r).mp v
  have f := (M.adj b r).mp w
  have g := M.unique a b
  have h := M.orient x y
  have l := M.orient y x
  have m := M.orient a y
  have n := M.orient y a
  have p := M.orient a r
  have q := M.orient r a
  have s := M.orient b r
  have t := M.orient r b
  apply (M.adj c r).mpr
  unfold Model.Turn at i j k
  grind

namespace Example

def index : Fin 12 → graph.V :=
  ![v 0,v 1,v 2,v 3,v 4,v 5,v 6,w 0,w 1,z 0,z 1,z 2]

abbrev core : Graph where
  V := Fin 12
  finite := inferInstance
  adj := fun x y => graph.adj (index x) (index y)
  symm := fun _ _ => graph.symm _ _
  loopless := fun _ => graph.loopless _

def inside : Induced core graph := ⟨index,by unfold Function.Injective; decide,fun _ _ => rfl⟩

def first : Induced seed core where
  f := (![0,1,2,3,4,5,6] : Fin 7 → Fin 12)
  inj := by unfold Function.Injective; decide
  adj := by decide

theorem core_size : Fintype.card core.V = 12 := Fintype.card_fin _

theorem impossible : ¬Line core := by
  intro l
  obtain ⟨D,_,⟨M⟩⟩ := l.model
  obtain ⟨p,q,h⟩ := start_active false (M.pull first)
  have a : M.Turn (first.f p) (3 : Fin 12) (first.f q) := h
  have b : ∀ x, core.adj (first.f x) (9 : Fin 12) = false := by decide
  have c : ∀ x, core.adj (first.f x) (11 : Fin 12) = false := by decide
  have d : ∀ x, core.adj (first.f x) (8 : Fin 12) = false := by decide
  have i : M.Turn (3 : Fin 12) (7 : Fin 12) (9 : Fin 12) :=
    Model.turn (a.separate (b p) (b q)) rfl rfl
  have j : M.Turn (3 : Fin 12) (7 : Fin 12) (11 : Fin 12) :=
    Model.turn (a.separate (c p) (c q)) rfl rfl
  have k : M.Turn (3 : Fin 12) (7 : Fin 12) (8 : Fin 12) :=
    Model.turn (a.separate (d p) (d q)) rfl rfl
  have g := extra_edge (r := (10 : Fin 12)) i j k (by decide) rfl rfl
  exact Bool.false_ne_true g

end Example
end Squares
