import Truncate

namespace Critical
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

-- Smith's original simultaneous deletion layers, independent of score.
def DeadEnd (k : ℕ) (A : Pos n → Prop) (X : Pos n) :=
  A X ∧ ∀ D, Legal k X D → ¬A (after X D)

def Direct (k : ℕ) (A : Pos n → Prop) (X : Pos n) :=
  A X ∧ ∃ D, Legal k X D ∧ DeadEnd k A (after X D)

def alive (k : ℕ) : ℕ → Pos n → Prop
  | 0,_ => True
  | j+1,X => alive k j X ∧ ¬DeadEnd k (alive k j) X ∧ ¬Direct k (alive k j) X

variable {k j : ℕ} {A : Pos n → Prop} {X : Pos n}

theorem even_layer (h : ∀ Y, A Y ↔ 2*j≤R k Y) :
    DeadEnd k A X ↔ R k X=2*j := by
  constructor
  · rintro ⟨u,v⟩
    have a := (h X).mp u
    by_contra g
    obtain ⟨D,m,e⟩ := optimal_of_pos (show 0<R k X by omega)
    exact v D m ((h _).mpr (by omega))
  intro e
  refine ⟨(h _).mpr e.ge,fun D m a => ?_⟩
  have u := odd_child (show R k X%2=0 by omega) m
  have t := (h _).mp a
  omega

theorem odd_layer (h : ∀ Y, A Y ↔ 2*j≤R k Y) :
    Direct k A X ↔ R k X=2*j+1 := by
  constructor
  · rintro ⟨a,D,m,z⟩
    have e := (even_layer h).mp z
    have u := even_child m (by omega)
    have t := (h _).mp a
    omega
  intro e
  obtain ⟨D,m,t⟩ := optimal_of_pos (show 0<R k X by omega)
  exact ⟨(h _).mpr (by omega),D,m,(even_layer h).mpr (by omega)⟩

theorem active_layer (k j : ℕ) (X : Pos n) : alive k j X ↔ 2*j≤R k X := by
  induction j generalizing X with
  | zero => simp [alive]
  | succ j ih =>
    rw [alive,ih,even_layer ih,odd_layer ih]
    omega

theorem smith (k j : ℕ) (X : Pos n) :
    (DeadEnd k (alive k j) X ↔ R k X=2*j) ∧
    (Direct k (alive k j) X ↔ R k X=2*j+1) :=
  ⟨even_layer (active_layer k j),odd_layer (active_layer k j)⟩

end
end Critical
