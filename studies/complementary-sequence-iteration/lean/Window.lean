import Iteration

noncomputable section
namespace Wu
open Finset
open scoped Classical

variable {B : ℕ → ℕ} {x y n t i j : ℕ}

/-- Geometric partial sum up to, but excluding, exponent j. -/
def geom (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => s * geom s j + 1

theorem geom_pos (s j : ℕ) : 1 ≤ geom s (j+1) := by rw [geom]; omega

theorem geom_lt {s : ℕ} (hs : 2 ≤ s) (j : ℕ) : geom s j < s^j := by
  induction j with
  | zero => simp [geom]
  | succ j ih =>
    rw [geom,pow_succ]
    nlinarith [Nat.mul_le_mul_left s ih]

theorem geom_ge (s j : ℕ) : s^j ≤ geom s (j+1) := by
  induction j with
  | zero => simp [geom]
  | succ j ih =>
    rw [geom,pow_succ]
    nlinarith

/-- If the last w gaps equal s, all radii through the next step are explicit. -/
theorem exact_radius {s w : ℕ} (hs : 2 ≤ s)
    (hw : ∀ r ≤ w, B (t-r) + s*r = B t)
    (j : ℕ) (hj : j ≤ i+1) (hi : s^i ≤ w) :
    radius B t (B t+1) j = geom s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hh := (geom_lt hs j).le.trans
      ((Nat.pow_le_pow_right (n := s) (by omega) (show j ≤ i by omega)).trans hi)
    rw [radius_next,ih (by omega),geom]
    have := hw _ hh
    omega

theorem exact_window (v : Valid B) {s : ℕ} (hs : 2 ≤ s)
    (ht : t = s^(i+1)) (ht' : B t+1 < B (t+1))
    (hw : ∀ r ≤ s^i, B (t-r) + s*r = B t) :
    first B (B t+1-t) (i+2) := by
  obtain ⟨hc,h⟩ := bracket v (Nat.lt_succ_self _) ht'
  have hh := exact_radius (i := i) hs hw (i+1) le_rfl le_rfl
  have hr : radius B t (B t+1) (i+1) < t := by
    rw [hh,ht]; exact geom_lt hs _
  have h₁ : ¬ done B (B t+1-t) (i+1) := by
    rw [stopping v h hc]; exact not_le_of_gt hr
  apply first_succ _ h₁
  rw [stopping v h hc,radius_next,hh]
  have hl : s^i ≤ geom s (i+1) := geom_ge _ _
  have hm := v.inc.monotone (Nat.sub_le_sub_left hl t)
  have h₂ := hw _ le_rfl
  have h₃ : t = s*s^i := by rw [ht,pow_succ']
  omega

end Wu
