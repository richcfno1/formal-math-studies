import Digraphs

/-! Local constraints on the endpoints of arcs of a simple orientation. -/
namespace Squares.Model
variable {G : Graph} {D : Type} (M : Model G D)

def Turn (x y z : G.V) := M.h x = M.t y ∧ M.h y = M.t z ∨
  M.h z = M.t y ∧ M.h y = M.t x

def Busy (y : G.V) := ∃ x z, M.Turn x y z

def Clean (y : G.V) := ∀ x, M.h x = M.h y ∨ M.t x = M.t y → x = y

def Same (x z : G.V) := M.h x = M.h z ∨ M.t x = M.t z

variable {M} {x y z w p q r : G.V}

theorem Turn.flip (a : M.Turn x y z) : M.Turn z y x := a.symm

theorem Turn.busy (a : M.Turn x y z) : M.Busy y := ⟨_,_,a⟩

theorem Turn.separate (a : M.Turn p x q)
    (b : G.adj p z = false) (c : G.adj q z = false) : ¬M.Same x z := by
  have e := M.adj p z
  have f := M.adj q z
  unfold Turn at a
  unfold Same
  grind

theorem turn (a : ¬M.Same x z) (b : G.adj x y) (c : G.adj z y) : M.Turn x y z := by
  have e := (M.adj x y).mp b
  have f := (M.adj z y).mp c
  unfold Same at a
  unfold Turn
  grind

theorem Turn.rotate (a : M.Turn x y z) (b : y ≠ w)
    (c : G.adj x w) (d : G.adj z w) : M.Turn y z w := by
  have e := (M.adj x w).mp c
  have f := (M.adj z w).mp d
  have u := M.unique y w
  have v := M.orient x y
  have l := M.orient y x
  have m := M.orient z y
  have n := M.orient y z
  unfold Turn at *
  grind

theorem fork (a : p ≠ q) (b : p ≠ r) (c : q ≠ r)
    (xp : G.adj x p) (xq : G.adj x q) (xr : G.adj x r)
    (yp : G.adj y p) (yq : G.adj y q) (yr : G.adj y r) : M.Same x y := by
  by_contra d
  have e := turn d xp yp
  have f := turn d xq yq
  have g := turn d xr yr
  have u := M.unique p q
  have v := M.unique p r
  have w := M.unique q r
  unfold Turn at *
  grind

theorem Same.corner (a : M.Same z w) (c : G.adj x w = false)
    (d : G.adj x z) (e : G.adj z y) (f : G.adj w y) : M.Turn x z y := by
  have g := M.adj x w
  have i := (M.adj x z).mp d
  have j := (M.adj z y).mp e
  have k := (M.adj w y).mp f
  have u := M.unique z w
  have v := M.orient z y
  have n := M.orient y z
  unfold Same at a
  unfold Turn
  grind

end Squares.Model
