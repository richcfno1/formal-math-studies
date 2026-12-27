import Closure

/-! The least and greatest supporting prices under one-sided constraints. -/
namespace Rent
open Finset

variable {V : Type} [Fintype V] [Nonempty V] {W : V → V → ℤ} {l u x : V → ℤ}

def liftFloor (C : V → V → ℤ) (l : V → ℤ) (j : V) : ℤ :=
  univ.sup' univ_nonempty (fun i => l i - C i j)

def lowerCap (C : V → V → ℤ) (u : V → ℤ) (i : V) : ℤ :=
  univ.inf' univ_nonempty (fun j => u j + C i j)

theorem floor_le (j : V) (a : ℤ) :
    liftFloor W l j ≤ a ↔ ∀ i, l i - W i j ≤ a := by simp [liftFloor]

theorem le_cap (i : V) (a : ℤ) :
    a ≤ lowerCap W u i ↔ ∀ j, a ≤ u j + W i j := by simp [lowerCap]

theorem floor_ge (C : V → V → ℤ) (l : V → ℤ) (i j : V) :
    l i - C i j ≤ liftFloor C l j := (floor_le j _).mp le_rfl i

theorem cap_le (C : V → V → ℤ) (u : V → ℤ) (i j : V) :
    lowerCap C u i ≤ u j + C i j := (le_cap i _).mp le_rfl j

theorem floor_above (h : Closed W) (l : V → ℤ) : l ≤ liftFloor W l := by
  intro i
  simpa [h.1] using floor_ge W l i i

theorem cap_below (h : Closed W) (u : V → ℤ) : lowerCap W u ≤ u := by
  intro i
  simpa [h.1] using cap_le W u i i

theorem floor_support (h : Closed W) (l : V → ℤ) : Supports W (liftFloor W l) := by
  intro i j
  rw [sub_le_iff_le_add, floor_le]
  intro k
  have := h.2 k i j
  have := floor_ge W l k j
  omega

theorem cap_support (h : Closed W) (u : V → ℤ) : Supports W (lowerCap W u) := by
  intro i j
  rw [sub_le_comm, le_cap]
  intro k
  have := h.2 i j k
  have := cap_le W u i k
  omega

theorem least_above (hx : Supports W x) (h : l ≤ x) : liftFloor W l ≤ x := by
  intro j
  rw [floor_le]
  intro i
  have := hx i j
  have : l i ≤ x i := h i
  omega

theorem greatest_below (hx : Supports W x) (h : x ≤ u) : x ≤ lowerCap W u := by
  intro i
  rw [le_cap]
  intro j
  have := hx i j
  have : x j ≤ u j := h j
  omega

theorem box_iff (h : Closed W) :
    (∃ x, Supports W x ∧ Inside l u x) ↔ liftFloor W l ≤ u := by
  refine ⟨fun ⟨_,hx,hl,hu⟩ => (least_above hx hl).trans hu, fun hu => ?_⟩
  exact ⟨_,floor_support h l,floor_above h l,hu⟩

theorem endpoints (h : Closed W) (hl : liftFloor W l ≤ u) :
    liftFloor W l ≤ lowerCap W u := greatest_below (floor_support h l) hl

end Rent
