import TriangleClass
import Mathlib.Analysis.Real.Sqrt

/-! Both orientations can be tight precisely from excess two thirds onwards. -/

namespace Kemeny

open Finset

variable {P : Fin 3 → Fin 3 → ℝ}

/-- The tangent bound at one half has an exact squared remainder. -/
theorem triangle_row {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ 1) :
    2 ≤ (1 - a) / a + (1 - b) / b ∧
      ((1 - a) / a + (1 - b) / b = 2 → a = 1/2 ∧ b = 1/2) := by
  have h :
      (1 - a) / a + (1 - b) / b = 2 + 4 * (1 - (a + b)) +
        (2 * a - 1)^2 / a + (2 * b - 1)^2 / b := by
    field_simp
    ring
  have ha' := div_nonneg (sq_nonneg (2 * a - 1)) ha.le
  have hb' := div_nonneg (sq_nonneg (2 * b - 1)) hb.le
  refine ⟨by linarith, fun he => ?_⟩
  have za : (2 * a - 1)^2 / a = 0 := by linarith
  have zb : (2 * b - 1)^2 / b = 0 := by linarith
  rw [div_eq_zero_iff] at za zb
  constructor
  · linarith [sq_eq_zero_iff.mp (za.resolve_right ha.ne')]
  · linarith [sq_eq_zero_iff.mp (zb.resolve_right hb.ne')]

/-- The first tight triangle with two supported orientations is unique. -/
theorem triangle_threshold (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1)
    (ht : Tight P) (hf : forward ∈ supported P) (hb : backward ∈ supported P) :
    2/3 ≤ excess P ∧ (excess P = 2/3 ↔ P = triangle (1/2)) := by
  let c (i : Fin 3) := (1 - P i (forward i)) / P i (forward i) +
    (1 - P i (backward i)) / P i (backward i)
  have hs (i : Fin 3) : P i (forward i) + P i (backward i) + P i i = 1 := by
    have h := hp.2 i
    rw [Fin.sum_univ_three] at h
    fin_cases i <;> norm_num [forward, backward] at h ⊢ <;> linarith
  have hr (i : Fin 3) : 2 ≤ c i ∧
      (c i = 2 → P i (forward i) = 1/2 ∧ P i (backward i) = 1/2) :=
    triangle_row (step_pos hp hf i) (step_pos hp hb i) (by linarith [hs i, hp.1 i i])
  have hlo : 6 ≤ ∑ i, c i := by
    have h := sum_le_sum (s := univ) fun i _ => (hr i).1
    norm_num at h
    exact h
  obtain ⟨f, hmem, h⟩ := odds_stability hp hd hx
  have he := triangle_equal hp hd hx ht hf hb
  have hs' : ∑ i, c i = 2 * odds P f := by
    change ∑ i, (_ + _) = _
    rw [sum_add_distrib]
    change odds P forward + odds P backward = _
    rcases tour_three (mem_supported.mp hmem).1 with rfl | rfl <;> rw [he] <;> ring
  norm_num [price] at h
  have hl : 2/3 ≤ excess P := by
    have h3 : 3 ≤ odds P f := by linarith
    linarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr hx.le)]
  refine ⟨hl, ?_, ?_⟩
  · intro hx'
    rw [hx'] at h
    have heq : ∑ _ : Fin 3, (2 : ℝ) = ∑ i, c i := by norm_num; linarith
    have hw (i : Fin 3) : c i = 2 :=
      ((sum_eq_sum_iff_of_le (fun i _ => (hr i).1)).mp heq i (mem_univ _)).symm
    funext i j
    obtain ⟨ha, hb'⟩ := (hr i).2 (hw i)
    have hz : P i i = 0 := by linarith [hs i]
    fin_cases i <;> fin_cases j <;> norm_num [forward, backward, triangle] at ha hb' hz ⊢ <;>
      assumption
  · intro heq
    obtain ⟨h1, h2⟩ := triangle_masses (p := 1/2) (by norm_num) (by norm_num)
    norm_num [heq, excess, h1, h2]

/-- The exceptional family attains every excess in the half-open interval. -/
theorem triangle_range {d : ℝ} (hd : 2/3 ≤ d) (hu : d < 1) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1/2 ∧ Law (triangle p) ∧ 0 < oneMass (triangle p) ∧
      excess (triangle p) = d ∧ Tight (triangle p) ∧
      forward ∈ supported (triangle p) ∧ backward ∈ supported (triangle p) := by
  let s := 6 / (2 + d) - 2
  have hden : 0 < 2 + d := by linarith
  have hs : 0 < s := by
    unfold s
    rw [sub_pos, lt_div_iff₀ hden]
    linarith
  have hl : s ≤ 1/4 := by
    unfold s
    rw [sub_le_iff_le_add, div_le_iff₀ hden]
    linarith
  let p := (1 - Real.sqrt (1 - 4 * s)) / 2
  have hroot := Real.sq_sqrt (show 0 ≤ 1 - 4 * s by linarith)
  have hp : 0 < p := by
    unfold p
    nlinarith [sq_nonneg (1 - Real.sqrt (1 - 4 * s))]
  have hp' : p ≤ 1/2 := by
    unfold p
    linarith [Real.sqrt_nonneg (1 - 4 * s)]
  have hp1 : p < 1 := by linarith
  have hsolve : p * (1 - p) = s := by
    unfold p
    linarith
  obtain ⟨hlaw,hm,_,_,_,ho⟩ := triangle_sharp hp hp1
  refine ⟨p, hp, hp', hlaw, hm, ?_, ?_, ?_⟩
  · obtain ⟨ha,hb⟩ := triangle_masses hp hp1
    rw [excess, ha, hb, hsolve, Fintype.card_fin]
    have hs' : 0 < 2 + s := by linarith
    norm_num
    rw [sub_eq_iff_eq_add, div_eq_iff hs'.ne']
    unfold s
    field_simp
    ring
  · intro f hf
    simpa using (ho _ hf).symm.le
  · simp [triangle_support hp hp1]

end Kemeny
