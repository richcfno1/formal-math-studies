import Dynamics

/-! Compress each directed walk to forward moves and a single waiting site. -/

noncomputable section
namespace Traffic

variable {s v : ℤ → ℝ} {c : ℝ} {i : ℤ} {t d j : ℕ}

def cost (s v : ℤ → ℝ) (c : ℝ) (i : ℤ) (t d j : ℕ) : ℝ :=
  drift s c i d + ((t : ℝ) - d) * (v (i+j) - c)

theorem work_le_drift (s v : ℤ → ℝ) (c : ℝ) (i : ℤ) (t : ℕ) :
    work s v c t i ≤ drift s c i t := by
  induction t generalizing i with
  | zero => simp [work, drift]
  | succ t ih =>
    rw [work, drift_step]
    exact (min_le_right _ _).trans (add_le_add_left (ih (i+1)) _)

theorem moved (s v : ℤ → ℝ) (c : ℝ) (i : ℤ) (t d j : ℕ) :
    cost s v c i (t+1) (d+1) (j+1) = cost s v c (i+1) t d j + (s i - c) := by
  unfold cost
  rw [drift_step, show i + ((j+1 : ℕ) : ℤ) = i + 1 + j by omega]
  push_cast
  ring

theorem work_le (s v : ℤ → ℝ) (c : ℝ) (i : ℤ) (hj : j ≤ d) (hd : d ≤ t) :
    work s v c t i ≤ cost s v c i t d j := by
  induction t generalizing i d j with
  | zero =>
    obtain rfl : d = 0 := by omega
    simp [work, cost, drift]
  | succ t ih =>
    rcases hd.eq_or_lt with h|h
    · subst d
      simpa [cost] using work_le_drift s v c i (t+1)
    rw [work]
    cases j with
    | zero =>
      refine (min_le_left _ _).trans ?_
      have b := ih i (Nat.zero_le d) (by omega)
      unfold cost at *
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one] at *
      linarith
    | succ j =>
      cases d with
      | zero => omega
      | succ d =>
        rw [moved]
        exact (min_le_right _ _).trans (add_le_add_left (ih _ (by omega) (by omega)) _)

theorem work_attains (s v : ℤ → ℝ) (c : ℝ) (i : ℤ) (t : ℕ) :
    ∃ d j, j ≤ d ∧ d ≤ t ∧ work s v c t i = cost s v c i t d j := by
  suffices ∃ d j, j ≤ d ∧ d ≤ t ∧ cost s v c i t d j ≤ work s v c t i by
    obtain ⟨d, j, a, b, e⟩ := this
    exact ⟨d, j, a, b, le_antisymm (work_le _ _ _ _ a b) e⟩
  induction t generalizing i with
  | zero => exact ⟨0, 0, le_rfl, le_rfl, by simp [cost, work, drift]⟩
  | succ t ih =>
    rw [work]
    rcases le_total (work s v c t i + (v i - c)) (work s v c t (i+1) + (s i - c)) with h|h
    · rw [min_eq_left h]
      obtain ⟨d, j, a, b, e⟩ := ih i
      rcases le_total (v i) (v (i+j)) with u|u
      · refine ⟨d, 0, Nat.zero_le _, by omega, ?_⟩
        have pos : (0 : ℝ) ≤ (t : ℝ) - d := sub_nonneg.mpr (Nat.cast_le.mpr b)
        unfold cost at *
        push_cast
        rw [add_zero]
        linarith [mul_nonneg pos (sub_nonneg.mpr u)]
      · refine ⟨d, j, a, by omega, ?_⟩
        unfold cost at *
        push_cast
        linarith
    · rw [min_eq_right h]
      obtain ⟨d, j, a, b, e⟩ := ih (i+1)
      exact ⟨d+1, j+1, by omega, by omega, by rw [moved]; exact add_le_add_left e _⟩

theorem work_eq_iff (s v : ℤ → ℝ) (c : ℝ) (i : ℤ) (t : ℕ) (x : ℝ) :
    work s v c t i = x ↔
    (∀ d j, j ≤ d → d ≤ t → x ≤ cost s v c i t d j) ∧
    ∃ d j, j ≤ d ∧ d ≤ t ∧ cost s v c i t d j ≤ x := by
  constructor
  · rintro rfl
    obtain ⟨d, j, a, b, e⟩ := work_attains s v c i t
    exact ⟨fun _ _ a' b' => work_le _ _ _ _ a' b', d, j, a, b, e.ge⟩
  · rintro ⟨h, d, j, a, b, e⟩
    obtain ⟨k, l, f, g, z⟩ := work_attains s v c i t
    exact le_antisymm ((work_le _ _ _ _ a b).trans e) (z ▸ h _ _ f g)

end Traffic
