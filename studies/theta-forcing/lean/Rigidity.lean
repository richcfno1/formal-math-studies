import Applications
import Renyi
import FlatWalk
import Rectangle

/-! Descent of equality from the terminal law to the one-edge support. -/

namespace Theta
open Real
variable {V : Type} [Fintype V] [Nonempty V]

theorem regular_degKL (W : Host V) (hr : ∀ x, deg W x = p W) : degKL W = 0 := by
  simp only [degKL, stat, hr, avg_const, sub_self, zero_div]

theorem joint_flat (W : Host V) (s : Spine) (hr : ∀ x, deg W x = p W) (hp : 0 < p W)
    (c : ℝ) :
    (∀ x y, joint W s x y = 0 ∨ joint W s x y = c) ↔ flat W (len s - 1) c := by
  simp only [flat, joint_regular W s hr hp, Nat.sub_add_cancel (len_pos s),
    div_eq_iff (pow_pos hp (len s)).ne', zero_mul]

theorem flat_rectangle (W : Host V) (hr : ∀ x, deg W x = p W) (hp : 0 < p W)
    (c : ℝ) (hc : 0 < c) (h : flat W 1 c) : Rectangular W := by
  intro x u y v hu hy hv
  have h₁ : 0 < path W 1 u v := path_follow W 0 (by rw [W.symm]; exact hy) hv
  have h₂ := flat_neighbor W hr hp 0 c hc h (show 0 < W.w u x by rw [W.symm]; exact hu) v
  rw [h₂] at h₁
  exact pos_of_mul_pos_right h₁ hp.le

/-- A regular host saturates the entropy bound at a single moment and
distance at least two exactly when its positive entries have one common
value and its support obeys three-corner completion. -/
theorem entropy_equality (W : Host V) (s : Spine) (m : ℕ)
    (hr : ∀ x, deg W x = p W) (hp : 0 < p W) (hn : 2 ≤ len s) :
    logGap W s m = (m + 1 : ℝ) * jointKL W s ↔
      Rectangular W ∧ ∃ b : ℝ, 0 < b ∧ ∀ x y, W.w x y = 0 ∨ W.w x y = b := by
  rw [logGap, size, renyi_equality W s m hr hp]
  constructor
  · rintro ⟨c, hc, h⟩
    have hf := flat_descend W hr hp _ c hc ((joint_flat W s hr hp c).mp h)
    refine ⟨flat_rectangle W hr hp c hc (hf 1 (by omega)), c * p W, mul_pos hc hp, ?_⟩
    simpa only [flat, path, walk, zero_add, pow_one] using hf 0 (Nat.zero_le _)
  · rintro ⟨h, b, hb, he⟩
    refine ⟨b / p W, div_pos hb hp, (joint_flat W s hr hp _).mpr ?_⟩
    apply rectangle_flat W hr hp _ (div_pos hb hp) _ h
    rwa [div_mul_cancel₀ _ hp.ne']

/-- The entropy bound can be tight simultaneously at every replication
number and distance, even for nonconstant hosts. -/
theorem involution_equality (σ : V → V) (hσ : Function.Involutive σ)
    (s : Spine) (m : ℕ) :
    let W := involutionHost σ hσ
    logGap W s m = (m + 1 : ℝ) * log (Fintype.card V : ℝ) ∧
      jointKL W s = log (Fintype.card V : ℝ) := by
  let W := involutionHost σ hσ
  let c := (Fintype.card V : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have hp : 0 < p W := by rw [show p W = 1 / c from involution_density σ hσ]; positivity
  have hr (x : V) : deg W x = p W := (involution_degree σ hσ x).trans (involution_density σ hσ).symm
  have h := (joint_flat W s hr hp c).mpr (involution_flat σ hσ _)
  have hd (x y : V) : joint W s x y * log (joint W s x y) = joint W s x y * log c := by
    rcases h x y with e | e <;> simp [e]
  have hq : jointKL W s = log c := by
    simp only [jointKL, hd, avg_mul_right, joint_avg W s hp, one_mul]
  exact ⟨((renyi_equality W s m hr hp).mpr ⟨c, hc, h⟩).trans
    (congrArg (fun a => (m+1 : ℝ) * a) hq), hq⟩

end Theta
