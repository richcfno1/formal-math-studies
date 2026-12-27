import Iterates

/-! Count each starting position, allowing overlaps. -/

namespace Bonacci

open List

def occ (b : Word) : Word → Int
  | [] => 0
  | x :: w => (if b <+: x :: w then 1 else 0) + occ b w

theorem occ_nonneg (b w : Word) : 0 ≤ occ b w := by
  induction w with
  | nil => exact Int.le_refl _
  | cons a w ih => rw [occ]; split <;> omega

theorem occ_pos {b w : Word} (hb : b ≠ []) : 0 < occ b w ↔ b <:+: w := by
  induction w with
  | nil => simp [occ, hb]
  | cons a w ih =>
    have := occ_nonneg b w
    rw [occ, infix_cons_iff, ← ih]
    by_cases h : b <+: a :: w
    · simp [h]; omega
    · simp [h]

theorem occ_exclude {b w : Word} {x : Nat} (hx : x ∈ b) (hn : x ∉ w) :
    occ b w = 0 := by
  have hb : b ≠ [] := by intro h; simp [h] at hx
  have ht : ¬ (0 < occ b w) := fun h => hn ((occ_pos hb).mp h |>.subset hx)
  have := occ_nonneg b w
  omega

theorem occ_append (b u v : Word) : occ b u + occ b v ≤ occ b (u ++ v) := by
  induction u with
  | nil => simp [occ]
  | cons a u ih =>
    rw [cons_append, occ, occ]
    by_cases h : b <+: a :: u
    · have h' : b <+: a :: (u ++ v) := prefix_append_of_prefix h
      simp only [h, h', ite_true]; omega
    · rw [ite_eq_right h]; split <;> omega

theorem blocked_start {b u v : Word} {x y : Nat} (h : x ∉ b ∨ y ∉ b) :
    b <+: (u ++ [x]) ++ y :: v ↔ b <+: u ++ [x] := by
  refine ⟨fun ⟨t, ht⟩ => ?_, prefix_append_of_prefix⟩
  rcases append_eq_append_iff.mp ht.symm with ⟨a, rfl, ha⟩ | ⟨a, ha, _⟩
  · cases a with
    | nil => simp
    | cons z a =>
      have hz : y = z := (cons.inj ha).1
      simp [hz] at h
  · exact ⟨a, ha.symm⟩

theorem occ_blocked {b : Word} (u v : Word) {x y : Nat} (h : x ∉ b ∨ y ∉ b) :
    occ b ((u ++ [x]) ++ y :: v) = occ b (u ++ [x]) + occ b (y :: v) := by
  induction u with
  | nil =>
    have he : (b <+: x :: y :: v) ↔ (b <+: [x]) := blocked_start (u := []) h
    simp only [nil_append, cons_append, occ, he, Int.add_zero]
  | cons a u ih =>
    have he : (b <+: a :: ((u ++ [x]) ++ y :: v)) ↔ (b <+: a :: (u ++ [x])) :=
      blocked_start (u := a :: u) h
    simp only [cons_append, occ, ih, he, Int.add_assoc]

theorem occ_lift (d : Nat) (b w : Word) : occ (lift d b) (lift d w) = occ b w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have he : lift d b <+: lift d (x :: w) ↔ b <+: x :: w := by
      rw [prefix_iff_eq_take, prefix_iff_eq_take]
      unfold lift
      rw [length_map, ← map_take, map_inj_right (by intro a c h; omega)]
    change occ (lift d b) ((x+d) :: lift d w) = _
    change (lift d b <+: (x+d) :: lift d w) ↔ b <+: x :: w at he
    simp only [occ, ih, he]

theorem occ_small {d x : Nat} {b : Word} (hx : x ∈ b) (h : x < d) (u : Word) :
    occ b (lift d u) = 0 := by
  apply occ_exclude hx
  rw [lift_mem]
  rintro ⟨a, _, ha⟩
  omega

end Bonacci
