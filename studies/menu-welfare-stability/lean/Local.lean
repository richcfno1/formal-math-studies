import Profiles

/-!
# Local realization of arbitrary nonnegative slack profiles

The scalar budget is necessary globally. Every normalized profile
satisfying it is realized along a segment issuing from the optimizer.
-/
open Filter
open scoped Topology
open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}
variable {y : ℕ → ℝ}

def budget (n : ℕ) (b : ℝ) (r y : ℕ → ℝ) :=
  b*scale b r n*y n + ∑ i ∈ range n, coeff b r i * y (i+1)

def Direction (n : ℕ) (b : ℝ) (r y : ℕ → ℝ) : Prop :=
  (∀ i < n, 0 ≤ y (i+1)) ∧ budget n b r y = scale b r n - (1-b)

def tilt (y : ℕ → ℝ) (i : ℕ) := if i = 0 then 0 else y i - 1

theorem leakage_profile {δ : ℝ} (hn : 0 < n)
    (he : ∀ i < n, side b r w (i+1) = R + δ*y (i+1)) :
    leakage n b r w R = δ * budget n b r y := by
  have he' : side b r w n = R + δ*y n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact he k (Nat.lt_succ_self _)
  unfold leakage budget
  rw [he', mul_add δ, mul_sum]
  congr 1
  · ring
  apply sum_congr rfl
  intro i hi
  rw [charge,he i (mem_range.mp hi),coeff]
  ring

theorem profile_necessary (hb : Mix b) (hn : 0 < n) (hf : Feasible n V r w)
    {δ : ℝ} (hδ : 0 < δ) (h : Guarantees n V b r w (value b (scale b r n) - δ))
    (he : ∀ i < n, side b r w (i+1) = value b (scale b r n) - δ + δ*y (i+1)) :
    Direction n b r y := by
  constructor
  · intro i hi
    rw [← mul_nonneg_iff_of_pos_left hδ]
    have ht := guarantee_side hf.1 (hf.2.1.symm ▸ h) hi
    linarith only [ht,he i hi]
  apply mul_left_cancel₀ hδ.ne'
  rw [← leakage_profile hn he, leakage_eq hb hf]
  ring

theorem tilt_total (hb : Mix b) (hr : Ladder r) (hn : 0 < n) (hy : Direction n b r y) :
    mass (response b r (tilt y)) n = 0 := by
  have he (i) (_hi : i < n) : side b r (response b r (tilt y)) (i+1) = -1 + 1*y (i+1) := by
    rw [response_side hb hr (show tilt y 0 = 0 by simp [tilt])]
    simp [tilt]
    ring
  have ht := prefix_defect hr b (-1) (response b r (tilt y)) n
  rw [leakage_profile hn he,hy.2] at ht
  apply mul_left_cancel₀ (mul_pos hb.1 (scale_pos hb hr n)).ne'
  linarith only [ht]

theorem profile_realization (hb : Mix b) (hr : Ladder r) (hn : 0 < n)
    (hy : Direction n b r y) :
    ∀ᶠ δ in 𝓝 (0:ℝ), 0 ≤ δ →
      ∃ w, Feasible n (price r n) r w ∧
        Guarantees n (price r n) b r w (value b (scale b r n) - δ) ∧
        ∀ i < n, side b r w (i+1) = value b (scale b r n) - δ + δ*y (i+1) := by
  let z := response b r (tilt y)
  let m := weights b (value b (scale b r n)) r
  have hm : ∀ i, 0 < m i := weights_pos hb hr (value_pos hb (scale_ge hb hr n))
  filter_upwards [shift_pos n z hm] with δ hδ
  intro hd
  have he (i) (_hi : i < n) :
      side b r (shift m z δ) (i+1) = value b (scale b r n) - δ + δ*y (i+1) := by
    unfold z m
    rw [shift_side, weights_side hb hr, response_side hb hr (show tilt y 0 = 0 by simp [tilt])]
    simp [tilt]
    ring
  have hw : ∀ i < n, 0 ≤ shift m z δ i := fun i hi => (hδ i hi).le
  refine ⟨_,⟨hr,rfl,hw,?_⟩,(guarantee_iff hb hr hn hw).mpr ?_,he⟩
  · rw [shift_mass, show mass m n = 1 from weights_total hb hr hn,
      show mass z n = 0 from tilt_total hb hr hn hy]
    ring
  intro i hi
  rw [he i hi]
  exact le_add_of_nonneg_right (mul_nonneg hd (hy.1 i hi))

end Menu
