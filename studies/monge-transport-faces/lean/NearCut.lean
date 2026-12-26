import Orientation

/-! At a close pair of prefixes a probe has at most two interfering cuts.
Their weights obey a product inequality even at the largest allowed dose. -/
namespace Monge

variable {n m : ℕ} {a : Axis n → ℝ} {b : Axis m → ℝ} {h : ℝ} {x y z : Cut n m}

def weight (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ) (x : Cut n m) :=
  max 0 (h - |skew a b x|)

theorem weight_pos : 0 < weight a b h x ↔ |skew a b x| < h := by
  simp [weight]

theorem weight_nonneg (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ) (x : Cut n m) :
    0 ≤ weight a b h x := le_max_left ..

theorem far_decreases (ha : Admissible a b h) (hx : h ≤ |skew a b x|)
    (hne : y ≠ x) (he : entry a b h x y ≠ 0) : |skew a b y| < |skew a b x| := by
  rcases entry_cases ha he with ⟨hs,hf,_,hy⟩ | ⟨hs,hf,_,hy⟩
  · have hg := (forward_gap ha hne hf).1
    rw [abs_of_nonpos hs] at hx ⊢
    exact abs_lt.mpr ⟨by linarith [ha.1], by linarith⟩
  · have hg := (forward_gap ha (Ne.symm hne) hf).1
    rw [abs_of_pos hs] at hx ⊢
    exact abs_lt.mpr ⟨by linarith, by linarith [ha.1]⟩

theorem near_structure (ha : Admissible a b h) (hx : 0 < weight a b h x)
    (hne : y ≠ x) (he : entry a b h x y ≠ 0) :
    arc a b x y ∧ entry a b h x y = weight a b h y ∧
      0 < weight a b h y ∧ weight a b h x + weight a b h y ≤ h := by
  have hd := weight_pos.mp hx
  rcases entry_cases ha he with ⟨hs,hf,hr,hy⟩ | ⟨hs,hf,hr,hy⟩
  · obtain ⟨hg,hstep⟩ := forward_gap ha hne hf
    rw [abs_of_nonpos hs] at hd
    have hpos : 0 ≤ skew a b y := by linarith
    have hw : weight a b h x = h + skew a b x := by
      rw [weight, abs_of_nonpos hs, max_eq_right (by linarith), sub_neg_eq_add]
    have hw' : weight a b h y = h - skew a b y := by
      rw [weight, abs_of_nonneg hpos, max_eq_right (by linarith)]
    rw [arc, ite_eq_left hs, hr, ramp_positive hpos hy, hw, hw']
    exact ⟨hstep (by linarith), rfl, by linarith, by linarith⟩
  · obtain ⟨hg,hstep⟩ := forward_gap ha (Ne.symm hne) hf
    rw [abs_of_pos hs] at hd
    have hneg : skew a b y ≤ 0 := by linarith
    have hw : weight a b h x = h - skew a b x := by
      rw [weight, abs_of_pos hs, max_eq_right (by linarith)]
    have hw' : weight a b h y = h - -skew a b y := by
      rw [weight, abs_of_nonpos hneg, max_eq_right (by linarith)]
    rw [arc, ite_eq_right (not_le.mpr hs), hr, ramp_positive (neg_nonneg.mpr hneg) hy, hw, hw']
    exact ⟨hstep (by linarith), rfl, by linarith, by linarith⟩

theorem arc_order (har : arc a b x y) :
    orderKey y < orderKey x ∨ orderKey x < orderKey y := by
  unfold arc step at har
  unfold orderKey
  split at har <;> omega

theorem arc_unique (hy : arc a b x y) (hz : arc a b x z)
    (hs : (orderKey y < orderKey x ∧ orderKey z < orderKey x) ∨
      (orderKey x < orderKey y ∧ orderKey x < orderKey z)) : y = z := by
  unfold arc step at hy hz
  unfold orderKey at hs
  apply Prod.ext <;> apply Fin.ext <;> split at hy <;> split at hz <;> first | omega | contradiction

end Monge
