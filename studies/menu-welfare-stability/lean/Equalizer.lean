import Ledger

/-! The probability distribution equalizing all left limits. -/
open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}

def weights (b R : ℝ) (r : ℕ → ℝ) (i : ℕ) :=
  if i = 0 then R * r 0 / scale b r 1 else (1-b)*R*(r i - 1)/scale b r (i+1)

theorem weights_pos (hb : Mix b) (hr : Ladder r) (hR : 0 < R) (i : ℕ) :
    0 < weights b R r i := by
  unfold weights
  split
  · exact div_pos (mul_pos hR (ratio_pos hr 0)) (scale_pos hb hr _)
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hb.2) hR) (sub_pos.mpr (hr i)))
    (scale_pos hb hr _)

theorem weights_tail (hb : Mix b) (hr : Ladder r) (R : ℝ) (hk : k ≠ 0) :
    scale b r (k+1) * weights b R r k = (1-b)*R*(r k - 1) := by
  simp only [weights, hk, ↓reduceIte]
  exact mul_div_cancel₀ _ (scale_pos hb hr _).ne'

theorem weights_head (hb : Mix b) (hr : Ladder r) (R : ℝ) :
    factor b (r 0) * weights b R r 0 = R * r 0 := by
  have he : scale b r 1 = factor b (r 0) := by simp [scale]
  rw [← he]
  simp only [weights, ↓reduceIte]
  exact mul_div_cancel₀ _ (scale_pos hb hr _).ne'

theorem weights_mass (hb : Mix b) (hr : Ladder r) (R : ℝ) (k : ℕ) :
    scale b r (k+1) * (R - b * mass (weights b R r) (k+1)) = (1-b)*R := by
  induction k with
  | zero =>
    rw [mass_step, show mass (weights b R r) 0 = 0 by simp [mass],
      show scale b r 1 = factor b (r 0) by simp [scale]]
    have h := weights_head hb hr R
    unfold factor at h ⊢
    linear_combination -b * h
  | succ k ih =>
    have h := weights_tail hb hr R (Nat.succ_ne_zero k)
    rw [scale_step] at h
    rw [mass_step, scale_step]
    unfold factor at h ⊢
    linear_combination (1-b+b*r (k+1))*ih - b*h

theorem weights_side (hb : Mix b) (hr : Ladder r) (R : ℝ) (k : ℕ) :
    side b r (weights b R r) (k+1) = R := by
  induction k with
  | zero =>
    apply mul_left_cancel₀ (ratio_pos hr 0).ne'
    rw [side_step hr, side_zero, weights_head hb hr, show mass (weights b R r) 0 = 0 by simp [mass]]
    ring
  | succ k ih =>
    apply mul_left_cancel₀ (ratio_pos hr (k+1)).ne'
    rw [side_step hr, ih]
    apply mul_left_cancel₀ (scale_pos hb hr (k+1)).ne'
    have h := weights_tail hb hr R (Nat.succ_ne_zero k)
    rw [scale_step] at h
    linear_combination h - (r (k+1)-1)*weights_mass hb hr R k

theorem weights_total (hb : Mix b) (hr : Ladder r) (hn : 0 < n) :
    mass (weights b (value b (scale b r n)) r) n = 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply mul_left_cancel₀ (mul_pos hb.1 (scale_pos hb hr (k+1))).ne'
  linear_combination value_identity hb (scale_ge hb hr (k+1)) -
    weights_mass hb hr (value b (scale b r (k+1))) k

theorem weights_opt (hb : Mix b) (hr : Ladder r) (hn : 0 < n) :
    let w := weights b (value b (scale b r n)) r
    Feasible n (price r n) r w ∧
    Guarantees n (price r n) b r w (value b (scale b r n)) := by
  intro w
  have h (i) (_hi : i < n) : 0 ≤ w i :=
    (weights_pos hb hr (value_pos hb (scale_ge hb hr n)) i).le
  exact ⟨⟨hr,rfl,h,weights_total hb hr hn⟩, (guarantee_iff hb hr hn h).mpr
    (fun i _ => (weights_side hb hr _ i).ge)⟩

end Menu
