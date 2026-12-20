import Turns

/-! A square and a copy of K₂,₃ sharing the edge 01.
The square is 3012. The biclique has classes {0,4} and {1,5,6}. -/
namespace Squares

structure Mark where
  G : Graph
  eq : DecidableEq G.V
  root : G.V

def Mark.Active (S : Mark) := ∀ {D : Type} (M : Model S.G D), M.Busy S.root

def Mark.Free (S : Mark) :=
  ∃ (D : Type) (_ : Finite D) (M : Model S.G D), M.Clean S.root

def seedAdj (x y : Fin 7) : Bool :=
  ((x == 0 || x == 4) && (y == 1 || y == 5 || y == 6)) ||
  ((y == 0 || y == 4) && (x == 1 || x == 5 || x == 6)) ||
  (x == 3 && (y == 0 || y == 2)) || (y == 3 && (x == 0 || x == 2)) ||
  (x == 1 && y == 2) || (y == 1 && x == 2)

abbrev seed : Graph where
  V := Fin 7
  finite := inferInstance
  adj := seedAdj
  symm := by decide
  loopless := by decide

abbrev start (s : Bool) : Mark where
  G := seed
  eq := inferInstanceAs (DecidableEq (Fin 7))
  root := (if s then 2 else 3 : Fin 7)

def direct : Model seed (Fin 7) where
  t := (![(1 : Fin 7),2,3,0,4,2,2] : Fin 7 → Fin 7)
  h := (![(2 : Fin 7),3,0,1,2,5,6] : Fin 7 → Fin 7)
  unique := by decide
  orient := by decide
  adj := by decide

theorem start_free (s : Bool) : (start s).Free := by
  refine ⟨Fin 7,inferInstance,direct,?_⟩
  cases s <;> unfold Model.Clean <;> decide

theorem start_active (s : Bool) : (start s).Active := by
  intro D
  change ∀ M : Model seed D, _
  intro M
  let e : Fin 7 := (0 : Fin 7)
  let f : Fin 7 := (1 : Fin 7)
  let g : Fin 7 := (2 : Fin 7)
  let r : Fin 7 := (3 : Fin 7)
  let h : Fin 7 := (4 : Fin 7)
  let i : Fin 7 := (5 : Fin 7)
  let j : Fin 7 := (6 : Fin 7)
  have u : M.Same e h := Model.fork (p := f) (q := i) (r := j)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
  have v : M.Turn r e f := u.corner rfl rfl rfl rfl
  have w : M.Turn e f g := v.rotate (by decide) rfl rfl
  have z : M.Turn f g r := w.rotate (by decide) rfl rfl
  have t : M.Turn g r e := z.rotate (by decide) rfl rfl
  cases s
  · exact t.busy
  · exact z.busy

end Squares
