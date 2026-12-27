import Arrival
import Basins

/-! From envelope equality to the first time the physical state rotates. -/

noncomputable section
namespace Traffic

variable {s v : ℤ → ℝ} {c δ : ℝ} {n t : ℕ}

theorem wave_gap (s : ℤ → ℝ) (c : ℝ) (n t : ℕ) (i : ℤ) :
    s i + wave s c n t (i+1) - wave s c n t i = phase s c n (i+t) := by
  unfold wave phase
  rw [show i + 1 + t = i + t + 1 by omega]
  have a := drift_step s c i t
  rw [drift] at a
  linarith

theorem error_flat (h : ∀ i, gap s v c t i = phase s c n (i+t)) (i : ℤ) (k : ℕ) :
    work s v c t i - wave s c n t i =
      work s v c t (i-k) - wave s c n t (i-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let y := i - ((k+1 : ℕ) : ℤ)
    have a := (h y).trans (wave_gap _ _ _ _ _).symm
    rw [gap, show y+1 = i-k by dsimp [y]; omega] at a
    rw [ih]
    change _ = work s v c t y - wave s c n t y
    linarith

theorem phase_iff (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0)
    (hv : FloorSpeed v c n) (t : ℕ) :
    (∀ i, gap s v c t i = phase s c n (i+t)) ↔ ∀ y, clock s v c n y ≤ t := by
  constructor
  · intro h y
    let i := y - t
    let k := age s c n y
    have z : clock s v c n (i-k+t) = 0 := by
      have b : peak s c n (i-k+t) = 0 := by
        rw [show i-k+t = y-k by dsimp [i]; omega]
        exact peak_reset hn hs hδ y
      simp only [clock, (age_zero _ _ _ _).mpr b, ↓reduceIte]
    have a := (arrival hn hs hδ hv (i-k) t).mpr (z.le.trans (Nat.zero_le _))
    have b := error_flat h i k
    rw [a, sub_self] at b
    have e := (arrival hn hs hδ hv i t).mp (sub_eq_zero.mp b)
    rwa [show i+t = y by dsimp [i]; omega] at e
  · intro h i
    have a (j : ℤ) := (arrival hn hs hδ hv j t).mpr (h _)
    rw [gap, a, a, wave_gap]

theorem rotates (hv : ∀ i, c ≤ v i) (h : ∀ i, gap s v c t i ≤ c) (k : ℕ) (i : ℤ) :
    gap s v c (t+k) i = gap s v c t (i+k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, parallel, ih, ih, min_eq_right ((h _).trans (hv _)),
      min_eq_right ((h _).trans (hv _)), sub_self, zero_add]
    congr 1
    omega

theorem rotation_iff (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0)
    (hv : FloorSpeed v c n) (t : ℕ) :
    (∀ i, gap s v c t i ≤ c) ↔ ∀ y, clock s v c n y ≤ t := by
  rw [← phase_iff hn hs hδ hv]
  constructor
  · intro h i
    let k := 2*(n-1)
    have a := (phase_iff hn hs hδ hv (t+k)).mpr
      (fun y => (clock_bound s hv y).trans (Nat.le_add_left _ t)) (i-k)
    rwa [rotates hv.1 h, sub_add_cancel, show i-k+((t+k : ℕ) : ℤ) = i+t by omega] at a
  · intro h i
    rw [h, phase_eq hn hs hδ]
    exact min_le_left _ _

theorem rotating_by (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0)
    (hv : FloorSpeed v c n) (ht : 2*(n-1) ≤ t) (i : ℤ) :
    gap s v c t i = phase s c n (i+t) :=
  (phase_iff hn hs hδ hv t).mpr (fun y => (clock_bound s hv y).trans ht) i

theorem rotation_basin (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0)
    (hv : FloorSpeed v c n) (r : ℤ → ℝ) :
    (∃ T, ∀ t ≥ T, ∀ i, gap s v c t i = r (i+t)) ↔
    ∃ p, Transfer s r c p ∧ Anchored p n := by
  rw [← basin_iff hn hs hδ]
  constructor
  · rintro ⟨T,h⟩
    funext y
    let k := T + 2*(n-1)
    have a := (rotating_by hn hs hδ hv (show 2*(n-1) ≤ k by dsimp [k]; omega) (y-k)).symm.trans
      (h k (by dsimp [k]; omega) _)
    rwa [sub_add_cancel] at a
  · rintro rfl
    exact ⟨2*(n-1), fun _ h => rotating_by hn hs hδ hv h⟩

end Traffic
