import Grid
namespace OddGrids

abbrev Mask := ℤ → Prop
def shut : Mask := fun _ => False
def flipMask (a : Mask) : Mask := fun i => ¬a i

structure Port where
  side : Mask
  cap : Mask

def Port.turn (c : Port) : Port := ⟨c.cap, c.side⟩
def normal (r : ℤ) (a : Mask) : Port :=
  ⟨fun i => i < r ∧ a i, fun i => i < r ∧ ¬a i⟩
def loose (z : Mask) : Port := ⟨shut,z⟩
def Stops (z : Mask) (n : ℤ) : Prop := ∀ i ≥ n, ¬z i

theorem normal_turn (r : ℤ) (a : Mask) :
    (normal r a).turn = normal r (flipMask a) := by
  simp [Port.turn,normal,flipMask]

structure Node where
  on : Prop
  enter : Prop
  leave : Prop

def Node.hi (u : Node) := u.on ∧ u.leave
def Node.ho (u : Node) := u.on ∧ u.enter
def Node.dn (u : Node) := u.on ∧ ¬u.enter
def Node.up (u : Node) := u.on ∧ ¬u.leave

def Legal (a b : Node) : Prop :=
  (a.on ∨ b.on) ∧ ¬(a.hi ∧ b.ho) ∧ ¬(a.ho ∧ b.hi) ∧
    ¬(a.dn ∧ b.dn) ∧ ¬(a.up ∧ b.up)

abbrev Field := ℤ → ℤ → Node

@[mk_iff lines_iff]
structure Lines (w h : ℤ) (f : Field) (a c : Port) : Prop where
  row : ∀ x y, 0 ≤ x → x+1 < w → 0 ≤ y → y < h →
    ((f x y).hi ↔ (f (x+1) y).ho)
  col : ∀ x y, 0 ≤ x → x < w → 0 ≤ y → y+1 < h →
    ((f x y).up ↔ (f x (y+1)).dn)
  left : ∀ y, 0 ≤ y → y < h → ((f 0 y).ho ↔ a.side y)
  bottom : ∀ x, 0 ≤ x → x < w → ((f x 0).dn ↔ a.cap x)
  right : ∀ y, 0 ≤ y → y < h → ((f (w-1) y).hi ↔ c.side (h-1-y))
  top : ∀ x, 0 ≤ x → x < w → ((f x (h-1)).up ↔ c.cap (w-1-x))

structure Weave (w h : ℤ) (a b c d : Port) (f g : Field) : Prop where
  red : Lines w h f a c
  blue : Lines w h g b d
  valid : ∀ x y, 0 ≤ x → x < w → 0 ≤ y → y < h → Legal (f x y) (g (w-1-x) y)

def Can (w h : ℤ) (a b c d : Port) : Prop :=
  ∃ f g, Weave w h a b c d f g

def Possible (r s k l : ℤ) : Prop :=
  ∀ a b c : Mask, ∃ z : Mask, Stops z (s + min k (r*s-k*l)) ∧
    Can (r+s+k) (r+s+l) (normal r a) (normal s b) (normal r c) (loose z)

theorem Legal.swap {a b : Node} (h : Legal a b) : Legal b a := by
  unfold Legal at *
  tauto

theorem Can.mirror {w h : ℤ} {a b c d : Port} (e : Can w h a b c d) :
    Can w h b a d c := by
  obtain ⟨f,g,u⟩ := e
  refine ⟨g,f,u.blue,u.red,?_⟩
  intro x y hx hX hy hY
  have eq := (u.valid (w-1-x) y (by omega) (by omega) hy hY).swap
  rwa [show w-1-(w-1-x)=x by omega] at eq

def Node.rev (v : Node) : Node := ⟨v.on,¬v.leave,¬v.enter⟩
def Node.turn (v : Node) : Node := ⟨v.on,¬v.enter,¬v.leave⟩

theorem Legal.turn {a b : Node} (h : Legal a b) : Legal a.rev b.turn := by
  simp [Legal,Node.hi,Node.ho,Node.up,Node.dn,Node.turn,Node.rev] at *
  tauto

def rev (w h : ℤ) (f : Field) : Field := fun x y => (f (w-1-y) (h-1-x)).rev
def turn (g : Field) : Field := fun x y => (g y x).turn

theorem Lines.turn {w h : ℤ} {a b : Port} {g : Field} (e : Lines w h g a b) :
    Lines h w (OddGrids.turn g) a.turn b.turn := by
  simp only [lines_iff, OddGrids.turn,Node.turn,Node.hi,Node.ho,Node.up,Node.dn,
    Port.turn,not_not]
  exact ⟨fun x y hx hX hy hY => e.col y x hy hY hx hX,
    fun x y hx hX hy hY => e.row y x hy hY hx hX, e.bottom,e.left,e.top,e.right⟩


theorem Lines.rev {w h : ℤ} {a b : Port} {f : Field} (e : Lines w h f a b) :
    Lines h w (OddGrids.rev w h f) b.turn a.turn := by
  simp only [lines_iff, OddGrids.rev,Node.rev,Node.hi,Node.ho,Node.up,Node.dn,Port.turn,not_not]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y hx hX hy hY
    have q := (e.col (w-1-y) (h-1-(x+1)) (by omega) (by omega) (by omega) (by omega)).symm
    rwa [show h-1-(x+1)+1=h-1-x by omega] at q
  · intro x y hx hX hy hY
    have q := (e.row (w-1-(y+1)) (h-1-x) (by omega) (by omega) (by omega) (by omega)).symm
    rwa [show w-1-(y+1)+1=w-1-y by omega] at q
  · intro y hy hY
    have q := e.top (w-1-y) (by omega) (by omega)
    rw [show w-1-(w-1-y)=y by omega] at q
    rw [sub_zero]
    exact q
  · intro x hx hX
    have q := e.right (h-1-x) (by omega) (by omega)
    rw [show h-1-(h-1-x)=x by omega] at q
    rw [sub_zero]
    exact q
  · intro y hy hY
    rw [sub_self]
    exact e.bottom _ (by omega) (by omega)
  · intro x hx hX
    rw [sub_self]
    exact e.left _ (by omega) (by omega)

theorem Can.rotate {w h : ℤ} {a b c d : Port} (e : Can w h a b c d) :
    Can h w c.turn b.turn a.turn d.turn := by
  obtain ⟨f,g,u⟩ := e
  refine ⟨rev w h f,turn g,u.red.rev,u.blue.turn,?_⟩
  intro x y hx hX hy hY
  have eq := (u.valid (w-1-y) (h-1-x) (by omega) (by omega) (by omega) (by omega)).turn
  rw [show w-1-(w-1-y)=y by omega] at eq
  exact eq

end OddGrids
