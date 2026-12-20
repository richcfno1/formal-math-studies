import CoreGraph

/-! Directed edges after deleting one of the twelve critical vertices.
The entry for the missing vertex is a placeholder. -/
namespace Squares.Example

def number : graph.V → Fin 17
  | .inl (.inl (.inl i)) => ![0,1,2,3,4,5,6] i
  | .inl (.inl (.inr i)) => ![7,8,9] i
  | .inl (.inr i) => ![10,11,12] i
  | .inr i => ![13,14,15,16] i

def table : Fin 12 → Fin 17 → Fin 18 × Fin 18 := ![
  ![(0,0),(0,1),(1,2),(2,3),(1,4),(4,5),(4,6),(3,7),(8,3),(3,9),(7,10),(11,7),(7,12),(11,13),(14,11),(15,11),(16,11)],
  ![(0,1),(0,0),(2,1),(1,3),(0,4),(5,0),(6,0),(3,7),(8,3),(3,9),(7,10),(11,7),(7,12),(11,13),(14,11),(15,11),(16,11)],
  ![(0,1),(1,2),(0,0),(3,0),(4,1),(1,5),(1,6),(7,3),(3,8),(9,3),(10,7),(7,11),(12,7),(13,11),(11,14),(11,15),(11,16)],
  ![(0,1),(1,2),(2,3),(0,0),(4,1),(1,5),(1,6),(7,8),(8,9),(9,10),(11,7),(7,12),(13,7),(14,12),(12,15),(12,16),(12,17)],
  ![(0,1),(1,2),(3,1),(1,4),(0,0),(5,0),(6,0),(4,7),(8,4),(4,9),(7,10),(11,7),(7,12),(11,13),(14,11),(15,11),(16,11)],
  ![(0,1),(1,2),(3,1),(1,4),(2,5),(0,0),(5,0),(4,6),(7,4),(4,8),(6,9),(10,6),(6,11),(10,12),(13,10),(14,10),(15,10)],
  ![(0,1),(1,2),(3,1),(1,4),(2,5),(5,0),(0,0),(4,6),(7,4),(4,8),(6,9),(10,6),(6,11),(10,12),(13,10),(14,10),(15,10)],
  ![(0,1),(1,2),(2,3),(3,0),(4,1),(1,5),(1,6),(0,0),(7,8),(0,7),(9,10),(10,11),(12,10),(13,11),(11,14),(11,15),(11,16)],
  ![(0,1),(1,2),(2,3),(3,0),(4,1),(1,5),(1,6),(0,7),(0,0),(0,8),(7,9),(10,7),(7,11),(10,12),(13,10),(14,10),(15,10)],
  ![(0,1),(1,2),(2,3),(3,0),(4,1),(1,5),(1,6),(0,7),(7,8),(8,3),(0,0),(9,10),(7,9),(11,10),(10,12),(10,13),(10,14)],
  ![(0,1),(1,2),(2,3),(3,0),(4,1),(1,5),(1,6),(0,7),(7,8),(8,3),(7,9),(0,0),(7,10),(11,12),(12,13),(12,14),(12,15)],
  ![(0,1),(1,2),(2,3),(3,0),(4,1),(1,5),(1,6),(0,7),(7,8),(8,3),(7,9),(9,10),(0,0),(11,10),(10,12),(10,13),(10,14)]]

def tail (i : Fin 12) (x : graph.V) := (table i (number x)).1
def head (i : Fin 12) (x : graph.V) := (table i (number x)).2

def Valid (i : Fin 12) : Prop :=
  ∀ x y : graph.V, index i ≠ x → index i ≠ y →
    (tail i x = tail i y → head i x = head i y → x = y) ∧
    (head i x = tail i y → head i y ≠ tail i x) ∧
    (graph.adj x y ↔ head i x = tail i y ∨ head i y = tail i x)

set_option synthInstance.maxSize 4096 in
theorem validate (i : Fin 12) : Valid i := by
  unfold Valid
  revert i
  decide +kernel

variable {H : Graph}

def partialModel (e : Induced H graph) (i : Fin 12) (a : ∀ x, index i ≠ e.f x) :
    Model H (Fin 18) where
  t := fun x => tail i (e.f x)
  h := fun x => head i (e.f x)
  unique := fun x y p q => e.inj ((validate i _ _ (a x) (a y)).1 p q)
  orient := fun x y => (validate i _ _ (a x) (a y)).2.1
  adj := by
    intro x y
    rw [e.adj]
    exact (validate i _ _ (a x) (a y)).2.2

theorem missing (e : Induced H graph) (i : Fin 12) (a : ∀ x, index i ≠ e.f x) :
    Line H := (partialModel e i a).line

end Squares.Example
