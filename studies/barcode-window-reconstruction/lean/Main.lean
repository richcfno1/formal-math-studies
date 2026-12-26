import Stability

namespace BarWindow

variable {n w : ℕ} {R X : Table}

theorem identifiable (h : Local n w R) :
    (∃! B, Fibre n w R B) ↔ lower w R = upper w R := by
  constructor
  · rintro ⟨B,_,hu⟩
    obtain ⟨ha,ea⟩ := lift_completion (extremal h).1
    obtain ⟨hb,eb⟩ := lift_completion (extremal h).2
    rw [← ea,← eb,hu _ ha,hu _ hb]
  · intro he
    refine ⟨_,(lift_completion (extremal h).1).1,?_⟩
    intro B hb
    have heq : ranks n B = lower w R := by
      funext i d
      have := bounds (fibre_iff.mp hb).2 i d
      rw [← he] at this
      exact le_antisymm this.2 this.1
    rw [← heq,recover hb.1.1]

/-- While a single gap of length t survives, all path subsegments
up to time t have exactly their parameter length in the sup metric. -/
theorem geodesic (h : Completion n w R X) {s t : ℤ} (hs : 0 ≤ s) (hst : s ≤ t)
    (i d : ℕ) (hw : t ≤ X i d - lower w R i d) :
    Completion n w R (toward w R X s) ∧ Completion n w R (toward w R X t) ∧
    Near (t-s) (toward w R X s) (toward w R X t) ∧
    toward w R X s i d - toward w R X t i d = t-s := by
  refine ⟨descend h hs,descend h (hs.trans hst),?_,?_⟩
  · intro j e
    unfold toward
    omega
  · unfold toward
    omega

/-- Failure of the opposite clipping direction, even at four vertices. -/
def raiseFloor (w : ℕ) (R : Table) (s : ℤ) (i d : ℕ) :=
  min (upper w R i d) (lower w R i d + s)

theorem asymmetry :
    ∃ R, Local 4 0 R ∧ ¬ Shape (raiseFloor 0 R 1) := by
  let R := flat 4 3 2
  refine ⟨R,flat_local (by decide) (by decide) _,?_⟩
  intro hs
  have hv := hs.2.2.2 0 1
  have hf : ¬ (raiseFloor 0 R 1 0 2 + raiseFloor 0 R 1 1 2 ≤
      raiseFloor 0 R 1 1 1 + raiseFloor 0 R 1 0 3) := by
    unfold R
    decide
  exact hf hv

end BarWindow
