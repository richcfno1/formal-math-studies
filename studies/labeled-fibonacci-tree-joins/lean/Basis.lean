import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

namespace FibTrees
noncomputable section


abbrev Point := ℤ × ℤ

def L (p : Point) : Point := (p.2-1,p.1+p.2-1)
def R (p : Point) : Point := (p.1+p.2,p.1+2*p.2)
def l (p : Point) : Point := (p.2-p.1,p.1+1)
def r (p : Point) : Point := (2*p.1-p.2,p.2-p.1)
def down : Bool → Point → Point
| false => L
| true => R
def up : Bool → Point → Point
| false => l
| true => r

variable {p q x y z : Point} {d : Bool}

@[simp] theorem down_up (d : Bool) (p : Point) : down d (up d p) = p := by
  cases d <;> ext <;> simp only [up,down,L,R,l,r] <;> omega

@[simp] theorem up_down (d : Bool) (p : Point) : up d (down d p) = p := by
  cases d <;> ext <;> simp only [up,down,L,R,l,r] <;> omega

inductive Path : Point → Point → Prop
| root (p : Point) : Path p p
| more (d : Bool) {x p : Point} : Path x p → Path x (up d p)

theorem trans (a : Path x y) (b : Path y z) : Path x z := by
  induction b with
  | root => exact a
  | more d _ ih => exact .more d (ih a)

theorem step (p : Point) (d : Bool) : Path (down d p) p := by
  simpa using Path.more d (Path.root (down d p))

theorem first (h : Path x p) : x = p ∨ ∃ d, Path x (down d p) := by
  cases h with
  | root => exact .inl rfl
  | more d h => exact .inr ⟨d,by rw [down_up];exact h⟩

theorem lastStep (h : Path x p) : x = p ∨ ∃ d, Path (up d x) p := by
  induction h with
  | root => exact .inl rfl
  | more d _ ih =>
    right
    rcases ih with rfl | ⟨b,h⟩
    · exact ⟨d,.root _⟩
    · exact ⟨b,.more d h⟩

inductive Node
| u (a b : ℤ)
| v (parent t : ℤ)
| absent

def root (p : Point) := Node.u p.1 p.2

def hop : Node → Bool → Node
| .u a b, false => .u (b-1) (a+(b-1))
| .u a b, true => .v a b
| .v z t, false => .u (z+t) (t+(z+t))
| _, _ => .absent

def walk : Node → List Bool → Node
| n, [] => n
| n, d::w => walk (hop n d) w

def observe : Node → Option (Bool × ℤ)
| .u a _ => some (false,a)
| .v _ t => some (true,t)
| .absent => none

def tree (p : Point) (w : List Bool) := observe (walk (root p) w)

def Sub (x p : Point) := ∃ w : List Bool, ∀ v, tree p (w++v) = tree x v

theorem walk_append (n : Node) (w v : List Bool) :
    walk n (w++v) = walk (walk n w) v := by
  induction w generalizing n with
  | nil => rfl
  | cons d w ih => exact ih _

theorem sub_walk : Sub x p ↔ ∃ w, walk (root p) w = root x := by
  unfold Sub tree
  simp only [walk_append]
  constructor
  · rintro ⟨w,h⟩
    refine ⟨w,?_⟩
    generalize walk (root p) w = n at *
    have a := h []
    have b := h [true]
    cases n <;> simp [observe,root,walk,hop] at a b ⊢
    exact ⟨a,b⟩
  · rintro ⟨w,e⟩
    exact ⟨w,by rw [e];intro; rfl⟩

def code : Bool → List Bool
| false => [false]
| true => [true,false]

theorem macro_step (p : Point) (d : Bool) :
    walk (root p) (code d) = root (down d p) := by
  cases d <;> simp only [code,walk,root,hop,down,L,R,Node.u.injEq] <;> grind

theorem path_walk (h : Path x p) : ∃ w, walk (root p) w = root x := by
  induction h with
  | root => exact ⟨[],rfl⟩
  | more d _ ih =>
    obtain ⟨w,e⟩ := ih
    exact ⟨code d ++ w,by rw [walk_append,macro_step,down_up,e]⟩

theorem missing (w : List Bool) : walk .absent w = .absent := by
  induction w with
  | nil => rfl
  | cons d _ h => exact h

theorem walk_path {p : Point} {w : List Bool} (e : walk (root p) w = root x) : Path x p := by
  match w with
  | [] =>
    have a : p=x := by simpa [walk,root,Prod.ext_iff] using e
    exact a ▸ Path.root _
  | false::w =>
    have b : walk (root (down false p)) w = root x := by
      rw [←macro_step,←walk_append]
      exact e
    exact trans (walk_path b) (step _ _)
  | [true] => simp [root,walk,hop] at e
  | true::true::w => simp [root,walk,hop,missing] at e
  | true::false::w =>
    have b : walk (root (down true p)) w = root x := by
      rw [←macro_step,←walk_append]
      exact e
    exact trans (walk_path b) (step _ _)
termination_by w.length

theorem correspondence (x p : Point) : Sub x p ↔ Path x p := by
  rw [sub_walk]
  exact ⟨fun ⟨_,e⟩ => walk_path e,path_walk⟩

end
end FibTrees
