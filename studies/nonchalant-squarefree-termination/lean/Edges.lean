import Tiles
namespace Nonchalant
open List

def outgoing : Tile → Walk
  | 0 => [1,4]
  | 1 => [8]
  | 2 => [5]
  | 3 => [5]
  | 4 => [6,7]
  | 5 => [9]
  | 6 => [1]
  | 7 => [2]
  | 8 => [3,9]
  | 9 => [12,0,10]
  | 10 => [1,4]
  | 11 => [0,10,12]
  | 12 => []

def edge (a b : Tile) : Bool := (outgoing a).contains b

inductive Path : Walk → Prop
  | last : Path [12]
  | step {a b : Tile} {w : Walk} : edge a b=true → Path (b::w) → Path (a::b::w)

theorem Path.pair {w : Walk} (p : Path w) (a b : Tile) (u : [a,b] <:+: w) : edge a b=true := by
  induction p with
  | last =>
    have h := u.length_le
    simp at h
  | @step i j w h _ ih =>
    rcases infix_cons_iff.mp u with v|v
    · obtain ⟨rfl,v'⟩ := cons_prefix_cons.mp v
      obtain ⟨rfl,_⟩ := cons_prefix_cons.mp v'
      exact h
    · exact ih v

theorem Path.cut {x w : Walk} {a : Tile} (p : Path (x++a::w)) : Path (a::w) := by
  induction x with
  | nil => exact p
  | cons i x ih =>
    rw [cons_append] at p
    have u : x++a::w ≠ [] := by simp
    generalize e : x++a::w = z at p u
    apply ih
    rw [e]
    cases p with
    | last => contradiction
    | step _ q => exact q
end Nonchalant
