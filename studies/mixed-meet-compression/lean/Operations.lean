import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-! # Coordinate operations on arbitrary finite set systems -/

namespace Orient
open Finset

abbrev Family (I : Type) := Finset (Finset I)

variable {I J : Type} [DecidableEq I]

/-- Move a row down only if the new row is absent. -/
def lower (i : I) (F : Family I) (x : Finset I) : Finset I :=
  if x.erase i ∈ F then x else x.erase i

def shift (i : I) (F : Family I) : Family I :=
  F.image (lower i F)

def expand (i : I) (F : Family I) : Family I :=
  F ∪ F.image (fun x => x.erase i)

def step (i : I) (A : J → Bool) (F : J → Family I) : J → Family I :=
  fun j => if A j then shift i (F j) else expand i (F j)

/-- Each instruction consists of a coordinate and a set of designated inputs. -/
abbrev Schedule (I J : Type) := List (I × (J → Bool))

def valid (s : Schedule I J) : Prop :=
  ∀ t ∈ s, ∃ j, t.2 j = true

def run (F : J → Family I) (s : Schedule I J) : J → Family I :=
  s.foldl (fun E t => step t.1 t.2 E) F

def compress (D : Family I) (s : Schedule I J) : Family I :=
  s.foldl (fun E t => shift t.1 E) D

def IsMeet (x : J → Finset I) (z : Finset I) : Prop :=
  ∀ i, i ∈ z ↔ ∀ j, i ∈ x j

variable [Fintype I]

noncomputable def product (F : J → Family I) : Family I := by
  classical
  exact univ.filter (fun z => ∃ x : J → Finset I, (∀ j, x j ∈ F j) ∧ IsMeet x z)

noncomputable def common (F : J → Family I) : Family I := by
  classical
  exact univ.filter (fun z => ∀ j, z ∈ F j)

end Orient
