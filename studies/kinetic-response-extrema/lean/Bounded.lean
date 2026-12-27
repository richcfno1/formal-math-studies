import Realization

open Finset Real
open scoped Classical
noncomputable section
namespace Kinetic
variable {I : Type*} [Fintype I]
variable {s : Setup I} {P Q : I → ℝ} {W : I → Channel} {t : ℝ}

variable {R x y : ℝ}

def Ceiling (R : ℝ) := (R - 1) / (R + 1) * log R
def Limited (R : ℝ) (P Q : I → ℝ) := ∀ i, P i ≤ R * Q i ∧ Q i ≤ R * P i
def chord (R x y : ℝ) := ((R^2 + 1) * x - 2 * R * y) / (R^2 - 1) * log R

theorem chord_gap (hr : 1 < R) (hx : 0 < x) (hy : 0 < y) :
    chord R x y - x * log (x / y) =
    ((R * x - y) * cell (R * y) x + (R * y - x) * R * cell (y / R) x) /
      (y * (R^2 - 1)) := by
  have hp : 0 < R := by linarith
  have hq : 0 < R^2 - 1 := by nlinarith
  rw [chord, cell, cell, log_div hx.ne' hy.ne',
    log_div (by positivity) hx.ne', log_mul hp.ne' hy.ne',
    log_div (by positivity) hx.ne', log_div hy.ne' hp.ne']
  field_simp
  ring

theorem chord_bound (hr : 1 < R) (hx : 0 < x) (hy : 0 < y)
    (hl : x ≤ R * y) (hu : y ≤ R * x) :
    0 ≤ chord R x y - x * log (x / y) ∧
      (chord R x y - x * log (x / y) = 0 ↔ x = R * y ∨ y = R * x) := by
  have hp : 0 < R := by linarith
  have hq : 0 < R^2 - 1 := by nlinarith
  have h1 := cell_nonneg (mul_pos hp hy) hx
  have h2 := cell_nonneg (div_pos hy hp) hx
  have h3 := sub_nonneg.mpr hl
  have h4 := sub_nonneg.mpr hu
  rw [chord_gap hr hx hy]
  refine ⟨by positivity, ?_⟩
  rw [div_eq_zero_iff, or_iff_left (mul_pos hy hq).ne']
  constructor
  · intro he
    by_cases hh : x = R * y
    · exact Or.inl hh
    · have hn := h1.lt_of_ne (Ne.symm (mt (cell_zero (mul_pos hp hy) hx).mp (Ne.symm hh)))
      right
      by_contra hn'
      have hp' := mul_pos (sub_pos.mpr (hu.lt_of_ne hn')) hn
      exact (add_pos_of_pos_of_nonneg hp' (mul_nonneg (mul_nonneg h3 hp.le) h2)).ne' he
  · rintro (he|he)
    · rw [(cell_zero (mul_pos hp hy) hx).mpr he.symm, ← he, sub_self]
      ring
    · rw [(cell_zero (div_pos hy hp) hx).mpr (Eq.symm ((eq_div_iff hp.ne').mpr
        (by rw [he, mul_comm]))), ← he, sub_self]
      ring

theorem sum_chord (hr : 1 < R) (hp : prob P) (hq : prob Q) :
    (∑ i, chord R (P i) (Q i)) = Ceiling R := by
  have h1 : 0 < R^2 - 1 := by nlinarith
  have h2 : 0 < R + 1 := by linarith
  simp only [chord, Ceiling, div_eq_mul_inv, ← sum_mul, sum_sub_distrib,
    ← mul_sum, hp.2, hq.2]
  field_simp
  ring

theorem kl_ceiling (hr : 1 < R) (hp : prob P) (hq : prob Q) (hl : Limited R P Q) :
    kl P Q ≤ Ceiling R ∧
      (kl P Q = Ceiling R ↔ ∀ i, P i = R * Q i ∨ Q i = R * P i) := by
  have h i := chord_bound hr (hp.1 i) (hq.1 i) (hl i).1 (hl i).2
  rw [← sum_chord hr hp hq, kl]
  constructor
  · exact sum_le_sum fun i _ => sub_nonneg.mp (h i).1
  · rw [eq_comm, ← sub_eq_zero, ← sum_sub_distrib,
      sum_eq_zero_iff_of_nonneg (fun i _ => (h i).1)]
    simp only [mem_univ, forall_const, (fun i => (h i).2)]


def topCost (s : Setup I) (R t : ℝ) := curve s (Ceiling R) (Ceiling R) t

def Contrast (R : ℝ) (W : I → Channel) : Prop :=
  ∀ i, 1 / R ≤ (W i).B * (W i).C / ((W i).A * (W i).D) ∧
    (W i).B * (W i).C / ((W i).A * (W i).D) ≤ R

theorem contrast_iff (s : Setup I) (hr : 1 < R) (hp : prob P) (hq : prob Q) :
    Contrast R (build s P Q) ↔ Limited R P Q := by
  have hR : 0 < R := by linarith
  unfold Contrast Limited
  apply forall_congr'
  intro i
  rw [affinity s i (hp.1 i) (hq.1 i), div_le_div_iff₀ hR (hq.1 i), one_mul,
    mul_comm (P i), div_le_iff₀ (hq.1 i), and_comm]

theorem production_upper (s : Setup I) (hr : 1 < R) (hp : prob P) (hq : prob Q)
    (hl : Limited R P Q) (ht : 0 ≤ t) :
    cost s (build s P Q) t ≤ topCost s R t ∧
      (cost s (build s P Q) t = topCost s R t ↔ ∀ i, P i = R * Q i ∨ Q i = R * P i) := by
  have hu : Limited R Q P := fun i => (hl i).symm
  obtain ⟨hb, he⟩ := kl_ceiling hr hp hq hl
  obtain ⟨hb', he'⟩ := kl_ceiling hr hq hp hu
  have hh := hi_pos s ht
  have ha := lo_pos s ht
  have hk := s.pos
  rw [production_identity s hp hq ht, topCost, curve, curve]
  refine ⟨by gcongr, ?_⟩
  constructor
  · intro hh'
    apply he.mp
    by_contra hn
    have h1 := mul_pos hk (mul_pos hh (sub_pos.mpr (hb.lt_of_ne hn)))
    have h2 := mul_nonneg hk.le (mul_nonneg ha.le (sub_nonneg.mpr hb'))
    linarith only [hh', h1, h2]
  · intro h
    rw [he.mpr h, he'.mpr (fun i => (h i).symm)]

theorem extremizers (hn : 2 ≤ Fintype.card I) (hr : 1 < R) :
    ∃ P Q : I → ℝ, prob P ∧ prob Q ∧ Limited R P Q ∧
      ∀ i, P i = R * Q i ∨ Q i = R * P i := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have hR : 0 < R := by linarith
  have ha : 0 < R + 1 := by linarith
  let P := spread i (R / (R + 1))
  let Q := spread i (1 / (R + 1))
  have hp : prob P := spread_prob i hn (by positivity) ((div_lt_one ha).mpr (by linarith))
  have hq : prob Q := spread_prob i hn (by positivity) ((div_lt_one ha).mpr (by linarith))
  have he (j : I) : P j = R * Q j ∨ Q j = R * P j := by
    by_cases hj : j = i
    · left
      simp [P, Q, spread, hj, div_eq_mul_inv]
    · right
      have hc := (count_aux i hn).1
      simp only [P, Q, spread, ite_eq_right hj]
      field_simp
      ring
  refine ⟨P,Q,hp,hq,?_,he⟩
  intro j
  have h1 := mul_le_mul_of_nonneg_right hr.le (hp.1 j).le
  have h2 := mul_le_mul_of_nonneg_right hr.le (hq.1 j).le
  rcases he j with h|h <;> constructor <;> linarith

end Kinetic
