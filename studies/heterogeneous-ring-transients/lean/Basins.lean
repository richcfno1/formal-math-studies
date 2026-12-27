import Backlog

/-! The phase map and a local description of every fibre, including zero drift. -/

noncomputable section
namespace Traffic

variable {s r p : ℤ → ℝ} {c δ : ℝ} {n : ℕ}

def phase (s : ℤ → ℝ) (c : ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  s i + peak s c n i - peak s c n (i+1)

theorem phase_eq (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0) (i : ℤ) :
    phase s c n i = min c (s i + peak s c n i) := by
  rw [phase, peak_step hn hs hδ]
  rcases le_total (s i + peak s c n i) c with h|h
  · rw [min_eq_right h, max_eq_left (by linarith), sub_zero]
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring

theorem phase_cyclic (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0) :
    Cyclic (phase s c n) n := by
  intro i
  rw [phase_eq hn hs hδ, phase_eq hn hs hδ, peak_cyclic hn hs hδ, ((loop_iff _ _ _ _).mp hs).1]

def Reflection (s : ℤ → ℝ) (c : ℝ) (p : ℤ → ℝ) : Prop :=
  ∀ i, p (i+1) = max 0 (p i + (s i - c))

def Anchored (p : ℤ → ℝ) (n : ℕ) : Prop :=
  ∀ y, ∃ k : ℕ, k ≤ n-1 ∧ p (y-k) = 0

theorem peak_anchored (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0) :
    Anchored (peak s c n) n :=
  fun y => ⟨_, (age_spec s c n y).1, peak_reset hn hs hδ y⟩

theorem reflection_nonneg (h : Reflection s c p) (i : ℤ) : 0 ≤ p i := by
  simpa only [sub_add_cancel] using (le_max_left 0 (p (i-1) + (s (i-1)-c))).trans_eq
    (h (i-1)).symm

theorem reflection_lower (h : Reflection s c p) (y : ℤ) (k : ℕ) :
    block s c y k + p (y-k) ≤ p y := by
  induction k generalizing y with
  | zero => simp [block, drift]
  | succ k ih =>
    obtain ⟨i,rfl⟩ : ∃ i, y = i+1 := ⟨y-1, by omega⟩
    rw [block_step, show i+1-((k+1 : ℕ) : ℤ) = i-k by omega, h i]
    exact le_max_of_le_right (by linarith [ih i])

/-- Follow the reflection back until the first zero, or pay the entire block. -/
theorem reflection_trace (h : Reflection s c p) (y : ℤ) (k : ℕ) :
    (∃ j, j < k ∧ p y = block s c y j ∧ p (y-j) = 0) ∨
    p y = block s c y k + p (y-k) := by
  induction k generalizing y with
  | zero => right; simp [block, drift]
  | succ k ih =>
    by_cases a : p y = 0
    · exact Or.inl ⟨0, by omega, a, by simpa using a⟩
    obtain ⟨i,rfl⟩ : ∃ i, y = i+1 := ⟨y-1, by omega⟩
    have e : p (i+1) = p i + (s i - c) := by
      rw [h i] at *
      exact max_eq_right (le_of_not_gt (fun g => a (max_eq_left g.le)))
    rcases ih i with ⟨j, b, g, q⟩|g
    · left
      refine ⟨j+1, by omega, ?_, ?_⟩
      · rw [block_step, e, g]
      · rwa [show i+1-((j+1 : ℕ) : ℤ) = i-j by omega]
    · right
      rw [block_step, show i+1-((k+1 : ℕ) : ℤ) = i-k by omega, e, g]
      ring

theorem automatic_anchor (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ < 0)
    (hp : Cyclic p n) (h : Reflection s c p) : Anchored p n := by
  intro y
  rcases reflection_trace h y n with ⟨j, b, _, q⟩|g
  · exact ⟨j, by omega, q⟩
  · have a := hp (y-n)
    rw [sub_add_cancel] at a
    rw [block, hs] at g
    exfalso
    linarith

theorem reflect_hit (h : Reflection s c p) (y : ℤ) {k : ℕ} (a : p (y-k) = 0) :
    ∃ j, j ≤ k ∧ p y = block s c y j := by
  rcases reflection_trace h y k with ⟨j, b, g, _⟩|g
  · exact ⟨j, b.le, g⟩
  · rw [a, add_zero] at g
    exact ⟨k, le_rfl, g⟩

theorem age_nearest (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0) (y : ℤ)
    {k : ℕ} (a : peak s c n (y-k) = 0) : age s c n y ≤ k := by
  obtain ⟨j, b, g⟩ := reflect_hit (peak_step hn hs hδ) y a
  exact (age_min g.symm).trans b

theorem reflection_unique (h : Reflection s c p) (ha : Anchored p n) : p = peak s c n := by
  funext y
  apply le_antisymm
  · obtain ⟨k, a, b⟩ := ha y
    obtain ⟨j, d, e⟩ := reflect_hit h y b
    rw [e]
    exact short_le_peak _ _ _ _ (d.trans a)
  · obtain ⟨k, _, b⟩ := peak_hit s c n y
    rw [← b]
    exact (le_add_of_nonneg_right (reflection_nonneg h _)).trans (reflection_lower h _ _)

def Transfer (s r : ℤ → ℝ) (c : ℝ) (p : ℤ → ℝ) : Prop :=
  ∀ i, 0 ≤ p i ∧ r i ≤ c ∧ s i = r i - p i + p (i+1) ∧ (0 < p (i+1) → r i = c)

theorem transfer_reflect (h : Transfer s r c p) : Reflection s c p := by
  intro i
  obtain ⟨_, a, b, d⟩ := h i
  rcases (h (i+1)).1.eq_or_lt with u|u
  · rw [max_eq_left (by linarith)]
    exact u.symm
  · rw [max_eq_right (by linarith [d u])]
    linarith [d u]

theorem phase_transfer (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0) :
    Transfer s (phase s c n) c (peak s c n) := by
  intro i
  refine ⟨peak_nonneg _ _ _ _, ?_, by unfold phase; ring, ?_⟩
  · rw [phase_eq hn hs hδ]
    exact min_le_left _ _
  · intro a
    rw [peak_step hn hs hδ] at a
    rw [phase_eq hn hs hδ, min_eq_left (by
      rcases lt_max_iff.mp a with b|b <;> linarith)]

theorem basin_iff (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0) :
    phase s c n = r ↔ ∃ p, Transfer s r c p ∧ Anchored p n := by
  constructor
  · rintro rfl
    exact ⟨_, phase_transfer hn hs hδ, peak_anchored hn hs hδ⟩
  · rintro ⟨p,h,a⟩
    rw [reflection_unique (transfer_reflect h) a] at h
    funext i
    unfold phase
    linarith [(h i).2.2.1]

theorem strict_basin (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ < 0) :
    phase s c n = r ↔ ∃ p, Transfer s r c p ∧ Cyclic p n := by
  constructor
  · rintro rfl
    exact ⟨_, phase_transfer hn hs hδ.le, peak_cyclic hn hs hδ.le⟩
  · rintro ⟨p,h,a⟩
    exact (basin_iff hn hs hδ.le).mpr ⟨_,h,automatic_anchor hn hs hδ a (transfer_reflect h)⟩

end Traffic
