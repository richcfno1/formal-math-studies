import Duality

/-! Local terms controlling departures from the extremal profiles. -/
open Finset
noncomputable section
namespace Wardrop
variable {I : Type*} {d : I → ℕ} {θ : I → ℝ} {β p : ℝ}
variable {E : Type*} [Fintype E] {k : E → ℕ} {q a x y : E → ℝ} {F : Set (E → ℝ)}
variable {m : ℕ} {t A X Y : ℝ}

theorem dual_interval (hc : Catalog d θ) (hs : Supports d θ p β)
    (ht : Allowed d θ m t) : β ≤ dual m (p*t) :=
  interval_line hc hs ht (touch_nonneg m (mul_pos hs.1 (allowed_pos hc ht)).le)

theorem constant_gap (p t A X Y β : ℝ) :
    tollGap 0 t A X Y p β = A*X*(p*t-β) + A*Y*(1-p*t) := by
  simp [tollGap,feedback]
  ring

theorem power_gap (hm : 0 < m) (ht : 0 ≤ p*t) (A X Y β : ℝ) :
    tollGap m t A X Y p β =
    A*X^(m+1)*(dual m (p*t)-β) + A*defect m Y (X * touch m (p*t)) := by
  have h := touch_eq hm ht
  unfold tollGap feedback dual line defect
  rw [mul_pow X _ (m+1),mul_pow X _ m]
  linear_combination A * X^m * (Y-X*touch m (p*t)) * h

theorem secant_lower (d : ℕ) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (X-Y)^2 * (max X Y)^d ≤ (X-Y)*(X^(d+1)-Y^(d+1)) := by
  rcases le_total X Y with h|h
  · rw [max_eq_right h]
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h d) hx
    rw [pow_succ X d,pow_succ Y d]
    linarith only [mul_le_mul_of_nonpos_left hp (sub_nonpos.mpr h)]
  rw [max_eq_left h]
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h d) hy
  rw [pow_succ X d,pow_succ Y d]
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h)]

theorem defect_lower (hm : 0 < m) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (X-Y)^2 * (max X Y)^(m-1) ≤ defect m X Y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [defect_step]
  exact (secant_lower d hx hy).trans
    (le_add_of_nonneg_left (mul_nonneg hy (defect_nonneg d hx hy)))

theorem edge_stability (hc : Catalog d θ) (hs : Supports d θ p β)
    (ht : Allowed d θ m t) (hm : 0 < m) (ha : 0 ≤ A) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    let Z := X*touch m (p*t)
    A*X^(m+1)*(dual m (p*t)-β) + A*(Y-Z)^2 * (max Y Z)^(m-1) ≤
      tollGap m t A X Y p β := by
  have h := (mul_pos hs.1 (allowed_pos hc ht)).le
  intro Z
  rw [power_gap hm h,mul_assoc A ((Y-Z)^2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (defect_lower hm hy (mul_nonneg hx (touch_nonneg m h))) ha)

theorem endpoint_control (hc : Catalog d θ) (hs : Supports d θ p β)
    {i : I} (hi : d i = m) (ht : 0 < t) :
    p*(t-θ i)*(1-touch m (p*t)) ≤ dual m (p*t) - β := by
  have h := support_line hc hs i (touch_nonneg m (mul_pos hs.1 ht).le)
  rw [hi] at h
  unfold dual line at *
  linarith only [h]

theorem total_control (hc : Catalog d θ) (hs : Supports d θ p β)
    (ha : Admitted d θ k q a) (hf : ∀ z ∈ F, ∀ e, 0 ≤ z e)
    (hx : Equilibrium F k q a x) (hy : y ∈ F) (e : E) :
    tollGap (k e) (q e) (a e) (x e) (y e) p β + p*vi k q a x y ≤
      cost k a y - β*cost k a x := by
  have h := single_le_sum (s := univ) (f := fun j =>
    tollGap (k j) (q j) (a j) (x j) (y j) p β)
    (fun j _ => gap_nonneg hc hs (ha j).1 (ha j).2 (hf x hx.1 j) (hf y hy j)) (mem_univ e)
  rw [gap_sum] at h
  linarith only [h]

end Wardrop
