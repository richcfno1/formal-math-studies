import Remainder

/-! Equality conditions, including coordinates with zero load. -/
open Finset
noncomputable section
namespace Wardrop
variable {I : Type*} {d : I → ℕ} {θ : I → ℝ} {β p : ℝ}
variable {E : Type*} [Fintype E] {k : E → ℕ} {q a x y : E → ℝ} {F : Set (E → ℝ)}
variable {m : ℕ} {t A X Y : ℝ}

theorem tight_iff (hc : Catalog d θ) (hs : Supports d θ p β)
    (ha : Admitted d θ k q a) (hf : ∀ z ∈ F, ∀ e, 0 ≤ z e)
    (hx : Equilibrium F k q a x) (hy : y ∈ F) :
    cost k a y = β*cost k a x ↔ vi k q a x y = 0 ∧
      ∀ e, tollGap (k e) (q e) (a e) (x e) (y e) p β = 0 := by
  have hsum := gap_sum k q a x y p β
  have hn (e : E) (_he : e ∈ univ) :=
    gap_nonneg hc hs (ha e).1 (ha e).2 (hf x hx.1 e) (hf y hy e)
  constructor
  · intro he
    have hv := hx.2 y hy
    have hv' : p*vi k q a x y ≤ 0 := by
      have h := sum_nonneg hn
      rw [hsum] at h
      linarith only [h,he]
    have hz := le_antisymm (nonpos_of_mul_nonpos_right hv' hs.1) hv
    refine ⟨hz, fun e => (sum_eq_zero_iff_of_nonneg hn).mp ?_ e (mem_univ _)⟩
    rw [hsum,he,hz]
    ring
  rintro ⟨hv,hg⟩
  rw [hv,sum_eq_zero (fun e _ => hg e)] at hsum
  linarith only [hsum]

theorem constant_tight (hc : Catalog d θ) (hs : Supports d θ p β)
    (ht : Allowed d θ 0 t) (ha : 0 < A) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    tollGap 0 t A X Y p β = 0 ↔ (X = 0 ∨ p*t = β) ∧ (Y = 0 ∨ p*t = 1) := by
  have h₁ := dual_interval hc hs ht
  rw [dual_const] at h₁
  have h₂ := (mul_le_of_le_one_left (allowed_pos hc ht).le hs.2.1).trans (allowed_cap hc ht)
  rw [constant_gap,add_eq_zero_iff_of_nonneg
    (mul_nonneg (mul_nonneg ha.le hx) (sub_nonneg.mpr h₁))
    (mul_nonneg (mul_nonneg ha.le hy) (sub_nonneg.mpr h₂))]
  simp [mul_eq_zero,ha.ne',sub_eq_zero,eq_comm (a := (1:ℝ)) (b := p*t)]

theorem power_tight (hc : Catalog d θ) (hs : Supports d θ p β)
    (ht : Allowed d θ m t) (hm : 0 < m) (ha : 0 < A) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    tollGap m t A X Y p β = 0 ↔
      (X = 0 ∨ dual m (p*t) = β) ∧ Y = X*touch m (p*t) := by
  have h := (mul_pos hs.1 (allowed_pos hc ht)).le
  have hZ := mul_nonneg hx (touch_nonneg m h)
  rw [power_gap hm h,add_eq_zero_iff_of_nonneg
    (mul_nonneg (mul_nonneg ha.le (pow_nonneg hx _)) (sub_nonneg.mpr (dual_interval hc hs ht)))
    (mul_nonneg ha.le (defect_nonneg _ hy hZ))]
  have hd : defect m Y (X*touch m (p*t)) = 0 ↔ Y = X*touch m (p*t) := by
    constructor
    · intro he
      by_contra hn
      exact (defect_pos hm hy hZ hn).ne' he
    intro he
    rw [he]
    simp [defect]
  simp [mul_eq_zero,ha.ne',sub_eq_zero,hd]

theorem active_extreme (hc : Catalog d θ) (hs : Supports d θ p β) (hb : β < 1)
    (ht : Allowed d θ m t) (he : dual m (p*t) = β) :
    (touch m (p*t) < 1 ∧ ∀ i, d i = m → t ≤ θ i) ∨
    (1 < touch m (p*t) ∧ ∀ i, d i = m → θ i ≤ t) := by
  have hne : touch m (p*t) ≠ 1 := by
    intro hz
    simp [dual,line,hz] at he
    exact hb.ne he.symm
  rcases hne.lt_or_gt with h|h
  · refine Or.inl ⟨h,fun i hi => ?_⟩
    have H := endpoint_control hc hs hi (allowed_pos hc ht)
    by_contra! hlt
    rw [he,sub_self] at H
    exact H.not_gt (mul_pos (mul_pos hs.1 (sub_pos.mpr hlt)) (sub_pos.mpr h))
  refine Or.inr ⟨h,fun i hi => ?_⟩
  have H := endpoint_control hc hs hi (allowed_pos hc ht)
  by_contra! hlt
  rw [he,sub_self] at H
  exact H.not_gt (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hs.1 (sub_neg.mpr hlt))
    (sub_neg.mpr h))

end Wardrop
