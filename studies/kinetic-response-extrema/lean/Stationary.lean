import Channels

open Finset Real
open scoped Classical
noncomputable section
namespace Kinetic
variable {I : Type*} [Fintype I]
variable {s : Setup I} {P Q : I → ℝ} {W : I → Channel} {t : ℝ}

structure Levels (I : Type*) where
  a : ℝ
  b : ℝ
  m : I → ℝ

def ScaleBy (d : ℝ) (z : Levels I) : Levels I :=
  ⟨d * z.a, d * z.b, fun i => d * z.m i⟩

def profile (s : Setup I) (t : ℝ) : Levels I := ⟨low s t, high s t, mid s t⟩

def baseline (p : Levels I) : Prop := 0 < p.a ∧ 0 < p.b ∧ ∀ i, 0 < p.m i

def mass (p z : Levels I) := p.a * z.a + p.b * z.b + ∑ i, p.m i * z.m i
def normZ (p : Levels I) (s : Setup I) (t : ℝ) := mass p (profile s t)
def density (p : Levels I) (s : Setup I) (t : ℝ) :=
  ScaleBy (normZ p s t)⁻¹ (profile s t)

def Conserved (s : Setup I) (W : I → Channel) (t : ℝ) (z : Levels I) : Prop :=
  (∀ i, z.m i * (W i).C - z.a * (W i).A = z.b * (W i).B - z.m i * (W i).D) ∧
  (∑ i, (z.m i * (W i).C - z.a * (W i).A)) =
    t * s.cap * (z.a * s.hi - z.b * s.lo)

variable {p z : Levels I}

theorem mass_scale (p z : Levels I) (d : ℝ) :
    mass p (ScaleBy d z) = d * mass p z := by
  simp only [mass, ScaleBy, mul_add, mul_sum, mul_left_comm d]

theorem norm_pos (s : Setup I) (hp : baseline p) (ht : 0 ≤ t) : 0 < normZ p s t :=
  add_pos_of_pos_of_nonneg
    (add_pos (mul_pos hp.1 (lo_pos s ht)) (mul_pos hp.2.1 (hi_pos s ht)))
    (sum_nonneg fun i _ => (mul_pos (hp.2.2 i) (mid_pos s ht i)).le)

theorem mass_one (s : Setup I) (hp : baseline p) (ht : 0 ≤ t) :
    mass p (density p s t) = 1 := by
  rw [density, mass_scale]
  exact inv_mul_cancel₀ (norm_pos s hp ht).ne'

theorem conserved_scale (h : Conserved s W t z) (d : ℝ) :
    Conserved s W t (ScaleBy d z) := by
  unfold Conserved
  simp only [ScaleBy, mul_assoc, ← mul_sub, ← mul_sum]
  exact ⟨fun i => congrArg (d * ·) (h.1 i), by rw [h.2]; ring⟩

theorem fit_stationary (h : Fits s W) (p : Levels I) (ht : 0 ≤ t) :
    Conserved s W t (density p s t) :=
  conserved_scale (z := profile s t) (h.2 t ht) _

theorem test_from_density (hp : baseline p) (ht : 0 ≤ t)
    (h : Conserved s W t (density p s t)) : Balanced s W t := by
  have he : ScaleBy (normZ p s t) (density p s t) = profile s t := by
    simp only [density, ScaleBy, ← mul_assoc, mul_inv_cancel₀ (norm_pos s hp ht).ne',
      one_mul]
  have hh := conserved_scale h (normZ p s t)
  rw [he] at hh
  exact hh

theorem elimination (hp : prob P) (hq : prob Q) (h : Conserved s (build s P Q) t z) :
    (∀ i, z.m i = (1 - s.f i) * z.a + s.f i * z.b) ∧
    z.b * low s t = z.a * high s t := by
  have hi (i : I) : z.m i = (1 - s.f i) * z.a + s.f i * z.b := by
    have hw := build_positive s hp hq i
    have hh := h.1 i
    apply mul_right_cancel₀ (add_pos hw.2.2.1 hw.2.2.2).ne'
    simp only [build, branch] at hh ⊢
    linear_combination hh
  have hs := h.2
  have he (i : I) :
      z.m i * (build s P Q i).C - z.a * (build s P Q i).A =
      z.b * (s.cap * P i) - z.a * (s.cap * Q i) := by
    rw [hi i]
    exact (branch_current (s.inner i).1 (s.inner i).2 _ _ _ _).1
  simp only [he, sum_sub_distrib, ← mul_sum, hp.2, hq.2] at hs
  refine ⟨hi, mul_left_cancel₀ s.pos.ne' ?_⟩
  unfold low high
  linarith only [hs]

theorem stationary_unique (h : Fits s W) (hp : baseline p) (ht : 0 ≤ t)
    (hc : Conserved s W t z) (hm : mass p z = 1) :
    z = density p s t := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := parametrization.mp h
  obtain ⟨hi, he⟩ := elimination hP hQ hc
  let d := z.a / low s t
  have ha : d * low s t = z.a := div_mul_cancel₀ _ (lo_pos s ht).ne'
  have hb : d * high s t = z.b := by
    rw [show d = _ from rfl, div_mul_eq_mul_div, ← he, mul_div_cancel_right₀ _ (lo_pos s ht).ne']
  have hz : ScaleBy d (profile s t) = z := by
    have hx : (fun i => d * mid s t i) = z.m := by
      funext i
      rw [hi i, mid, mul_add, mul_left_comm d, ha, mul_left_comm d, hb]
    simp only [ScaleBy, profile, ha, hb, hx]
  rw [← hz, mass_scale] at hm
  have hD : d = (normZ p s t)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff (norm_pos s hp ht).ne').mpr hm
  rw [hD] at hz
  exact hz.symm

end Kinetic
