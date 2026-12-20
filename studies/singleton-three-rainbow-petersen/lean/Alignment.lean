import Overlap

namespace Singleton

def compatible (p : Col) (y : Row) := total y ≤ 4 →
  (∀ r, covered (y r) (rev y r) (rot y r) (p.x r)) →
  ∀ r, p.x r=0 → y r=p.y r

instance (p : Col) (y : Row) : Decidable (compatible p y) := by
  unfold compatible
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem catalogue : ∀ s, (rows.all fun y => decide (compatible (phase s 0) y))=true := by
  decide +kernel

theorem nextCompat {p : Col} (h : ∀ y, compatible p y) (y : Row) : compatible (turn p) y := by
  intro t g r
  have a := rot_total (rev y)
  rw [rot_rev] at a
  have b := h (rev y) (a ▸ t) (by
    intro j
    fin_cases j
    · exact g 5
    · exact g 0
    · exact g 1
    · exact g 2
    · exact g 3
    · exact g 4)
  fin_cases r
  · exact b 1
  · exact b 2
  · exact b 3
  · exact b 4
  · exact b 5
  · exact b 0

theorem allCompat (s : Bool) (i : ℤ) (y : Row) : compatible (tile s i) y := by
  have H (n : ℕ) : ∀ v, compatible (tile s n) v := by
    induction n with
    | zero =>
      intro v
      exact of_decide_eq_true (List.all_eq_true.mp (catalogue s) v (rows_all v))
    | succ j h =>
      rw [Nat.cast_succ,←turn_tile]
      exact nextCompat h
  rw [tile,←asTile]
  exact H _ y

end Singleton
