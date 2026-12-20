import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Basic

/-! # Integral changes of basis for the intersection table on two chains

The masks for the three ground elements are 1, 2 and 4. Each matrix uses its
first argument for a source basis vector and its second for a target coordinate.
-/

namespace Wire

def left : Fin 3 → Nat := ![2, 6, 7]
def right : Fin 3 → Nat := ![1, 5, 7]
def output : Fin 7 → Nat := ![0, 1, 2, 4, 5, 6, 7]

def op : Fin 3 → Fin 3 → Fin 7 :=
  ![![0, 0, 2], ![0, 3, 5], ![1, 4, 6]]

theorem output_op : ∀ i j, output (op i j) = left i &&& right j := by
  decide +kernel

/-- First left row containing the output mask. -/
def a : Fin 7 → Fin 3 := ![0, 2, 0, 1, 2, 1, 2]

/-- First right row containing the output mask. -/
def b : Fin 7 → Fin 3 := ![0, 0, 2, 1, 1, 2, 2]

theorem left_contains : ∀ t i, output t &&& left i = output t ↔ a t ≤ i := by
  decide +kernel

theorem right_contains : ∀ t i, output t &&& right i = output t ↔ b t ≤ i := by
  decide +kernel

/-- First differences on the two input chains. -/
def f : Fin 3 → Fin 3 → ℤ :=
  ![![1, -1, 0], ![0, 1, -1], ![0, 0, 1]]

def g : Fin 3 → Fin 3 → ℤ := f

/-- Incidence of the seven output masks under inclusion. -/
def l (z t : Fin 7) : ℤ := if output t &&& output z = output t then 1 else 0

def f' (x i : Fin 3) : ℤ := if x ≤ i then 1 else 0

def g' : Fin 3 → Fin 3 → ℤ := f'

/-- Möbius inversion on the seven output masks. -/
def l' : Fin 7 → Fin 7 → ℤ :=
  ![![ 1,  0,  0,  0,  0,  0,  0],
    ![-1,  1,  0,  0,  0,  0,  0],
    ![-1,  0,  1,  0,  0,  0,  0],
    ![-1,  0,  0,  1,  0,  0,  0],
    ![ 1, -1,  0, -1,  1,  0,  0],
    ![ 1,  0, -1, -1,  0,  1,  0],
    ![ 0,  0,  0,  1, -1, -1,  1]]

theorem inputs_inverse : ∀ i j,
    (∑ x, f i x * f' x j) = (if i = j then 1 else 0) ∧
    (∑ x, f' i x * f x j) = (if i = j then 1 else 0) := by
  decide +kernel

theorem outputs_inverse : ∀ i j,
    (∑ x, l i x * l' x j) = (if i = j then 1 else 0) ∧
    (∑ x, l' i x * l x j) = (if i = j then 1 else 0) := by
  decide +kernel

/-- The intersection tensor becomes the incidence tensor of the seven pairs. -/
theorem op_to_edges : ∀ i j t,
    (∑ x : Fin 3, ∑ y : Fin 3, f x i * g y j * l (op x y) t) =
      if a t = i ∧ b t = j then 1 else 0 := by
  decide +kernel

/-- The inverse maps reconstruct the original intersection tensor. -/
theorem edges_to_op : ∀ i j t,
    (∑ e : Fin 7, f' (a e) i * g' (b e) j * l' e t) =
      if op i j = t then 1 else 0 := by
  decide +kernel

end Wire
