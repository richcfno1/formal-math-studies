import Bipartite

namespace Detect
namespace Lift

theorem arithmetic : ∀ a b : Fin 7, a+b-b=a ∧ a-b+b=a := by decide

abbrev Base := Fin 4
abbrev Level := Fin 7
abbrev Half := Base × Level
abbrev V := Bool × Half

def shift : Base → Base → Level := ![![0,0,0,0],![0,0,0,1],![0,0,0,3],![3,2,0,0]]

def offsets (s : Bool) (i j : Base) (u : Level) : Level :=
  if s then u - shift j i else u + shift i j

def jump (x : V) (j : Base) : V := (!x.1,j,offsets x.1 x.2.1 j x.2.2)

def neighbors (x : V) : Finset V :=
  match x.2.1 with
  | 0 => {jump x 1,jump x 2,jump x 3}
  | 1 => {jump x 0,jump x 2,jump x 3}
  | 2 => {jump x 0,jump x 1,jump x 3}
  | 3 => {jump x 0,jump x 1,jump x 2}

theorem jump_iff (x y : V) : y ∈ neighbors x ↔ y.2.1 ≠ x.2.1 ∧ y=jump x y.2.1 := by
  obtain ⟨s,i,u⟩ := x
  obtain ⟨t,j,v⟩ := y
  fin_cases i <;> fin_cases j <;> simp [neighbors,jump]

theorem reverse {x y : V} (e : y ∈ neighbors x) : x ∈ neighbors y := by
  obtain ⟨k,r⟩ := (jump_iff x y).mp e
  apply (jump_iff y x).mpr
  refine ⟨k.symm,?_⟩
  rw [r]
  obtain ⟨s,i,x⟩ := x
  cases s <;> simp [jump,offsets,(arithmetic _ _).1,(arithmetic _ _).2]

def net : Graph V where
  N := neighbors
  simple _ m := (jump_iff _ _ |>.mp m).1 rfl
  reverse := reverse

theorem cubic : net.Cubic := by
  rintro ⟨s,i,x⟩
  change (neighbors _).card=3
  fin_cases i <;> simp [neighbors,jump]

theorem bip : net.Bip Prod.fst := by
  intro x y h e
  obtain ⟨_,r⟩ := (jump_iff y x).mp h
  rw [r] at e
  simp [jump] at e

theorem size : Fintype.card V=56 := by simp [V,Half,Base,Level]

end Lift
end Detect
