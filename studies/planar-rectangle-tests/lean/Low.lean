import Margins
import Mathlib.Tactic.IntervalCases

/-! The remaining weighted line data on the triangle i+j ≤ 4. -/

namespace RectTest

def grid : List (ℕ × ℕ) :=
  [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)]

def far (L : List (ℕ × ℕ)) := L.filter fun z => decide (5 ≤ z.1+z.2)

def low (L : List (ℕ × ℕ)) (f : ℕ → ℕ → ℕ) : ℕ :=
  (grid.map fun z => L.count z * f z.1 z.2).sum

theorem far_perm {L M : List (ℕ × ℕ)} (h : Lines L M)
    (hl : edges L < 64) (hm : edges M < 64) : (far L).Perm (far M) := by
  rw [List.perm_iff_count]
  rintro ⟨i,j⟩
  by_cases hij : 5 ≤ i+j
  · have hk : decide (5 ≤ i+j) = true := decide_eq_true hij
    unfold far
    rw [List.count_filter (by exact hk), List.count_filter (by exact hk)]
    exact high h hl hm i j hij
  · have hp (S : List (ℕ × ℕ)) : (far S).count (i,j) = 0 := by
      rw [List.count_eq_zero]
      simp [far,hij]
    rw [hp, hp]

theorem grid_locate (z : ℕ × ℕ) (f : ℕ → ℕ → ℕ) :
    (grid.map fun t => (if (z == t) = true then 1 else 0) * f t.1 t.2).sum =
      if 5 ≤ z.1+z.2 then 0 else f z.1 z.2 := by
  by_cases h : 5 ≤ z.1+z.2
  · rw [ite_eq_left h]
    have hz : z ∉ grid := by
      intro k
      simp [grid] at k
      rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
    have hz0 : (grid.map fun t => (if (z == t) = true then 1 else 0) * f t.1 t.2) =
        grid.map (fun _ => (0 : ℕ)) := by
      apply List.map_congr_left
      intro t ht
      have hne : z ≠ t := fun e => hz (e.symm ▸ ht)
      simp [hne]
    rw [hz0]
    simp [grid]
  · rw [ite_eq_right h]
    obtain ⟨i,j⟩ := z
    dsimp at h
    have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> first | omega | simp [grid]

theorem expand (L : List (ℕ × ℕ)) (f : ℕ → ℕ → ℕ) :
    mass L f = low L f + mass (far L) f := by
  induction L with
  | nil => simp [mass, far, low, grid]
  | cons z L ih =>
    have he : low (z::L) f =
        low L f + if 5 ≤ z.1+z.2 then 0 else f z.1 z.2 := by
      unfold low
      simp only [List.count_cons, add_mul, List.sum_map_add, grid_locate]
    rw [he, show mass (z :: L) f = f z.1 z.2 + mass L f from rfl, ih]
    by_cases hz : 5 ≤ z.1+z.2
    · rw [ite_eq_left hz, show far (z::L) = z::far L by simp [far,hz],
        show mass (z :: far L) f = f z.1 z.2 + mass (far L) f from rfl]
      omega
    · rw [ite_eq_right hz, show far (z::L) = far L by simp [far,hz]]
      omega

theorem low_eq {L M : List (ℕ × ℕ)} (h : (far L).Perm (far M))
    (f : ℕ → ℕ → ℕ) (e : mass L f = mass M f) : low L f = low M f := by
  have t : mass (far L) f = mass (far M) f := (h.map (fun z : ℕ × ℕ => f z.1 z.2)).sum_eq
  rw [expand L, expand M, t] at e
  exact Nat.add_right_cancel e

theorem low_edges (L : List (ℕ × ℕ)) :
    low L (fun i j => 2^(i+j)) ≤ edges L := by
  change low L _ ≤ mass L (fun i j => 2^(i+j))
  rw [expand]
  exact Nat.le_add_right _ _

end RectTest
