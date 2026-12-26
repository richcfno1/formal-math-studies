import Stationary
import Divergence

open Finset Real
open scoped Classical
noncomputable section
namespace Kinetic
variable {I : Type*} [Fintype I]
variable {s : Setup I} {P Q : I → ℝ} {W : I → Channel} {t : ℝ}

def ep (x y : ℝ) := (x - y) * log (x / y)

def channelCost (a b m : ℝ) (w : Channel) :=
  ep (m * w.C) (a * w.A) + ep (b * w.B) (m * w.D)

def cost (s : Setup I) (W : I → Channel) (t : ℝ) :=
  ep (t * s.cap * low s t * s.hi) (t * s.cap * high s t * s.lo) +
  ∑ i, channelCost (low s t) (high s t) (mid s t i) (W i)

def production (p : Levels I) (s : Setup I) (W : I → Channel) (t : ℝ) :=
  cost s W t / normZ p s t

def floorCost (s : Setup I) (t : ℝ) :=
  drive s t * log (s.hi / s.lo)

def curve (s : Setup I) (A B t : ℝ) :=
  floorCost s t + s.cap * (high s t * A + low s t * B)

theorem ep_scale (x y : ℝ) {d : ℝ} (hd : 0 < d) :
    ep (x / d) (y / d) = ep x y / d := by
  rw [ep, div_div_div_cancel_right₀ hd.ne', ← sub_div, div_mul_eq_mul_div, ep]

theorem log_path {a b m A B C D : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) :
    log (m * C / (a * A)) + log (b * B / (m * D)) =
    log (b / a) + log (B * C / (A * D)) := by
  rw [log_div (by positivity) (by positivity), log_div (mul_pos hb hB).ne' (by positivity),
    log_div hb.ne' ha.ne', log_div (mul_pos hB hC).ne' (by positivity),
    log_mul hm.ne' hC.ne', log_mul ha.ne' hA.ne', log_mul hb.ne' hB.ne',
    log_mul hm.ne' hD.ne', log_mul hB.ne' hC.ne', log_mul hA.ne' hD.ne']
  ring

omit [Fintype I] in
theorem affinity (s : Setup I) (i : I) (hP : 0 < P i) (hQ : 0 < Q i) :
    let w := build s P Q i
    w.B * w.C / (w.A * w.D) = P i / Q i := by
  have hf := (s.inner i).1
  have hg := sub_pos.mpr (s.inner i).2
  have hk := s.pos
  simp only [build, branch]
  field_simp

theorem channel_account (s : Setup I) (hp : prob P) (hq : prob Q) (ht : 0 ≤ t) (i : I) :
    channelCost (low s t) (high s t) (mid s t i) (build s P Q i) =
    inward s (build s P Q) t i * log (high s t / low s t) +
      s.cap * (high s t * (P i * log (P i / Q i)) + low s t * (Q i * log (Q i / P i))) := by
  obtain ⟨hA,hB,hC,hD⟩ := build_positive s hp hq i
  have h := log_path (lo_pos s ht) (hi_pos s ht) (mid_pos s ht i) hA hB hC hD
  rw [affinity s i (hp.1 i) (hq.1 i)] at h
  have he := ((build_fits s hp hq).2 t ht).1 i
  rw [channelCost, ep, ep, ← inward, ← outward, ← he, ← mul_add, h,
    (build_current s P Q t i).1, ← inv_div (P i) (Q i), log_inv]
  ring

omit [Fintype I] in
theorem drive_account (s : Setup I) (ht : 0 ≤ t) :
    ep (t * s.cap * low s t * s.hi) (t * s.cap * high s t * s.lo) =
    drive s t * (log (s.hi / s.lo) - log (high s t / low s t)) := by
  rcases ht.eq_or_lt with he|hp
  · subst t
    simp [ep, drive]
  have ha := lo_pos s ht
  have hb := hi_pos s ht
  have hh := s.low.trans s.gap
  have hl := s.low
  have hk := s.pos
  rw [ep, drive, mul_assoc (t * s.cap), mul_assoc (t * s.cap), mul_div_mul_left _ _
    (mul_pos hp hk).ne', log_div (by positivity) (by positivity),
    log_mul ha.ne' hh.ne', log_mul hb.ne' hl.ne', log_div hh.ne' hl.ne',
    log_div hb.ne' ha.ne']
  ring


theorem production_identity (s : Setup I) (hp : prob P) (hq : prob Q) (ht : 0 ≤ t) :
    cost s (build s P Q) t = curve s (kl P Q) (kl Q P) t := by
  have hc := ((build_fits s hp hq).2 t ht).2
  simp only [cost, drive_account s ht, channel_account s hp hq ht, sum_add_distrib,
    ← sum_mul, ← mul_sum, hc, curve, floorCost, kl]
  ring

theorem cost_formula (h : Fits s W) (ht : 0 ≤ t) :
    cost s W t = curve s (kl (left s W) (right s W)) (kl (right s W) (left s W)) t := by
  obtain ⟨P, Q, hp, hq, rfl⟩ := parametrization.mp h
  rw [recover_left, recover_right, production_identity s hp hq ht]

theorem curve_floor (s : Setup I) (hp : prob P) (hq : prob Q) (ht : 0 ≤ t) :
    floorCost s t ≤ cost s (build s P Q) t ∧
    (cost s (build s P Q) t = floorCost s t ↔ P = Q) := by
  rw [production_identity s hp hq ht, curve]
  have hl := mul_nonneg (lo_pos s ht).le (kl_nonneg hq hp)
  refine ⟨le_add_of_nonneg_right (mul_nonneg s.pos.le
    (add_nonneg (mul_nonneg (hi_pos s ht).le (kl_nonneg hp hq)) hl)), ?_⟩
  constructor
  · intro he
    by_contra hn
    have ha := (kl_nonneg hp hq).lt_of_ne (Ne.symm (mt (kl_zero hp hq).mp hn))
    have hh := mul_pos s.pos (add_pos_of_pos_of_nonneg (mul_pos (hi_pos s ht) ha) hl)
    linarith only [he, hh]
  · rintro rfl
    simp [kl_self]

theorem sharp_floor (h : Fits s W) {p : Levels I} (hp : baseline p) (ht : 0 ≤ t) :
    floorCost s t / normZ p s t ≤ production p s W t ∧
    (production p s W t = floorCost s t / normZ p s t ↔ left s W = right s W) := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := parametrization.mp h
  rw [production, recover_left, recover_right, div_left_inj₀ (norm_pos s hp ht).ne']
  exact ⟨div_le_div_of_nonneg_right (curve_floor s hP hQ ht).1 (norm_pos s hp ht).le,
    (curve_floor s hP hQ ht).2⟩

end Kinetic
