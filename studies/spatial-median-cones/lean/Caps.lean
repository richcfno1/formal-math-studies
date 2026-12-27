import Forces

/-! Exactly which unit forces can a ball transmit? -/
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Spatial
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Finset I} {w r : I → ℝ} {z n : I → E}
variable {u v m : E} {D B : ℝ}
variable {x y a : E} {s t : ℝ}

def cosine (s : ℝ) := Real.sqrt (1-s^2)

def Cap (u : E) (s : ℝ) (x : E) : Prop :=
  ‖x‖ = 1 ∧ cosine s ≤ ⟪u,x⟫

def contact (D : ℝ) (u x : E) := D • u - (D*⟪u,x⟫) • x

theorem cosine_pos (hs : 0 ≤ s) (ht : s < 1) : 0 < cosine s :=
  Real.sqrt_pos_of_pos (by nlinarith)

theorem cosine_sq (hs : 0 ≤ s) (ht : s < 1) : cosine s ^ 2 = 1-s^2 :=
  Real.sq_sqrt (by nlinarith)

theorem cap_ball (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (D t : ℝ) :
    ‖D • u - t • x‖^2 = D^2*(1-⟪u,x⟫^2) + (t-D*⟪u,x⟫)^2 := by
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,hu,hx,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

theorem ball_away (hu : ‖u‖ = 1) (hD : 0 < D) (hs : s < 1) (ha : ‖a‖ ≤ D*s) :
    0 < ‖D • u - a‖ := by
  apply norm_pos_iff.mpr
  intro he
  have he' := sub_eq_zero.mp he
  rw [← he',norm_smul,Real.norm_eq_abs,abs_of_pos hD,hu,mul_one] at ha
  exact (mul_lt_of_lt_one_right hD hs).not_ge ha

theorem ray_cap (hu : ‖u‖ = 1) (hD : 0 < D) (hs : 0 ≤ s) (ht : s < 1)
    (ha : ‖a‖ ≤ D*s) : Cap u s (ray (D • u-a)) := by
  have hp := ball_away hu hD ht ha
  let x := ray (D • u-a)
  have hx : ‖x‖ = 1 := ray_norm hp
  have he := cap_ball hu hx D ‖D • u-a‖
  rw [show ‖D • u-a‖ • x = D • u-a from reconstruct hp,sub_sub_cancel] at he
  have hv : 0 < ⟪u,x⟫ := by
    have h : ⟪u,a⟫ ≤ D*s := (inner_le u a).trans (by simpa [hu] using ha)
    have hm : ⟪u,D • u-a⟫ = D-⟪u,a⟫ := by
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
      ring
    unfold x ray
    rw [real_inner_smul_right,hm]
    exact mul_pos (inv_pos.mpr hp) (sub_pos.mpr (h.trans_lt (mul_lt_of_lt_one_right hD ht)))
  refine ⟨hx,?_⟩
  change cosine s ≤ ⟪u,x⟫
  apply (pow_le_pow_iff_left₀ (cosine_pos hs ht).le hv.le (by decide : 2 ≠ 0)).mp
  rw [cosine_sq hs ht]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hD)
  linarith only [he,pow_le_pow_left₀ (norm_nonneg _) ha 2,
    sq_nonneg (‖D • u-a‖-D*⟪u,x⟫)]

theorem contact_cap (hu : ‖u‖ = 1) (hD : 0 < D) (hs : 0 ≤ s) (ht : s < 1)
    (hx : Cap u s x) :
    ‖contact D u x‖ ≤ D*s ∧ ray (D • u - contact D u x) = x := by
  have hp := (cosine_pos hs ht).trans_le hx.2
  constructor
  · apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hD.le hs) (by decide : 2 ≠ 0)).mp
    rw [contact,cap_ball hu hx.1]
    have he := pow_le_pow_left₀ (cosine_pos hs ht).le hx.2 2
    rw [cosine_sq hs ht] at he
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg D)]
  rw [contact,sub_sub_cancel]
  exact ray_smul (mul_pos hD hp) hx.1

theorem bounds_away (hu : ‖u‖ = 1) (hD : 0 < D) (hr : Inside S r)
    (hz : Bounds S r D z) : ∀ i ∈ S, 0 < ‖D • u - z i‖ :=
  fun i hi => ball_away hu hD (hr i hi) (hz i hi)

theorem reach_caps (hu : ‖u‖ = 1) (hD : 0 < D) (hB : 0 ≤ B) (hw : Data S w r)
    (hr : Inside S r) :
    Reach S w r D B u ↔ ∃ n, (∀ i ∈ S, Cap u (r i) (n i)) ∧ ‖sumVec S w n‖ ≤ B := by
  rw [reach_iff hB]
  have hw' (i) (hi : i ∈ S) := (hw i hi).1
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨fun i => ray (D • u-z i),fun i hi =>
      ray_cap hu hD (hw i hi).2 (hr i hi) (hz i hi),
      force_of_held hw' (bounds_away hu hD hr hz) hB h⟩
  rintro ⟨n,hn,h⟩
  let z i := contact D u (n i)
  have he (i) (hi : i ∈ S) := contact_cap hu hD (hw i hi).2 (hr i hi) (hn i hi)
  have hz : Bounds S r D z := fun i hi => (he i hi).1
  have heq : force S w z (D • u) = sumVec S w n :=
    sum_congr rfl (fun i hi => congrArg (fun y => w i • y) (he i hi).2)
  exact ⟨z,hz,held_of_force hw' (bounds_away hu hD hr hz) (heq.symm ▸ h)⟩

end Spatial
