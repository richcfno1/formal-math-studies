import Profile
import EdgeIso

/-! # The edge profile forces many square fibres

All quantities are in units of a single vertex of the cube.
The natural numbers a and b count vertices in fibres of sizes at most two
and at most three, respectively.
-/

namespace Trigger
noncomputable section

/-- Unfold three steps and use the upper third of the smaller cube. -/
theorem shape_eighth (n x : ℕ) (hn : 3 ≤ n)
    (lo : (2 : ℝ) ^ n ≤ 12 * x) (hi : 8 * (x : ℝ) ≤ (2 : ℝ) ^ n) :
    (x : ℝ) + (2 : ℝ) ^ n / 4 ≤ profile n x := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  have he : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ k * 8 := by rw [pow_add]; norm_num
  have h₀ : (x : ℝ) ≤ (2 : ℝ) ^ k := by linarith only [he, hi]
  have h₁ : (x : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; linarith
  have h₂ : (x : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by rw [pow_succ]; linarith
  have bound := (third_profile k x h₀).2.2.2.2 (by linarith only [he, lo])
  rw [edge_lower h₂, edge_lower h₁, edge_lower h₀]
  linarith only [he, bound]

/-- The excess over twice the size is at least the smaller of four times
the size and one twelfth of the cube. -/
theorem shape_small (n x : ℕ) (hx : 12 * (x : ℝ) ≤ (2 : ℝ)^n) :
    min (4 * (x : ℝ)) ((2 : ℝ)^n / 12) ≤ profile n x - 2 * x := by
  by_cases h : 48 * (x : ℝ) ≤ (2 : ℝ)^n
  · have hb := (scaled_profile n x 4 (by norm_num; linarith only [h])).1
    norm_num at hb
    exact (min_le_left _ _).trans (by linarith only [hb])
  refine (min_le_right _ _).trans ?_
  by_cases h' : 24 * (x : ℝ) ≤ (2 : ℝ)^n
  · have hb := (scaled_profile n x 3 (by norm_num; linarith only [h'])).2
      (by norm_num; linarith only [h])
    norm_num at hb
    linarith only [h, hb]
  · have hb := (scaled_profile n x 2 (by norm_num; linarith only [hx])).1
    norm_num at hb
    linarith only [h', hb]

/-- The two loss budgets force the square fibres to cover a positive
fraction of the cube even after charging the first two levels and the deficit. -/
theorem many_squares (n a b : ℕ) (hn : 6 ≤ n) (hab : a ≤ b)
    (hu : 3 * (b : ℝ) ≤ (2 : ℝ)^n)
    (s η : ℝ) (he : 0 ≤ η) (hs : s + (b : ℝ) ≤ (2 : ℝ)^n / 3)
    (h : let N := (2 : ℝ)^n
         let p := (a : ℝ)
         let q := (b : ℝ)
         let loss := (profile n a - 2*p)/6 + (profile n b - 2*q)/12
         (q-p)/18 + (N/3-q-s)/10 + loss + η ≤ N/60 ∧
           5*q/36 + p/9 + loss ≤ N/30) :
    (2 : ℝ)^n / 6 + 9 * (a : ℝ) + 10 * η ≤ s := by
  obtain ⟨h₁, h₂⟩ := h
  have hp : (0 : ℝ) ≤ a := by positivity
  have hpq : (a : ℝ) ≤ b := by exact_mod_cast hab
  have zp := (third_profile n a (by linarith)).2.1 (by linarith)
  have zq := (third_profile n b (by linarith)).2.1 hu
  have hq6 : 6 * (b : ℝ) ≤ (2 : ℝ)^n := by
    by_contra! hgt
    have band := third_band n b hu hgt.le
    linarith only [hp, zp, zq, h₂, band, hgt]
  have p3 := (scaled_profile n a 1 (by norm_num; linarith only [hpq, hq6])).1
  have q3 := (scaled_profile n b 1 (by norm_num; linarith only [hq6])).1
  norm_num at p3 q3
  have budget : (b : ℝ)/18 + (profile n b - 2 * b)/12 ≤ (2 : ℝ)^n / 60 := by
    linarith only [h₁, he, hs, p3, hp]
  have hq8 : 8 * (b : ℝ) ≤ (2 : ℝ)^n := by linarith only [budget, q3, hp, hpq]
  have hq12 : 12 * (b : ℝ) ≤ (2 : ℝ)^n := by
    by_contra! hgt
    have band := shape_eighth n b (by omega) hgt.le hq8
    linarith only [budget, q3, band, hgt]
  have hp12 : 12 * (a : ℝ) ≤ (2 : ℝ)^n := by linarith only [hpq, hq12]
  have mp := shape_small n a hp12
  have mq := shape_small n b hq12
  have mono := min_le_min (mul_le_mul_of_nonneg_left hpq
    (by norm_num : (0 : ℝ) ≤ 4)) (le_refl ((2 : ℝ)^n / 12))
  have cap : min (4 * (a : ℝ)) ((2 : ℝ)^n / 12) ≤ (2 : ℝ)^n / 15 := by
    linarith only [h₁, he, hs, hpq, mp, mq, mono]
  have hp60 : 60 * (a : ℝ) ≤ (2 : ℝ)^n := by
    by_contra! hgt
    have hpw : 0 < (2 : ℝ)^n := by positivity
    have : (2 : ℝ)^n / 15 < min (4 * (a : ℝ)) ((2 : ℝ)^n / 12) :=
      lt_min (by linarith only [hgt]) (by linarith only [hpw])
    exact this.not_ge cap
  have p6 := (scaled_profile n a 4 (by norm_num; linarith only [hp60, hp])).1
  have q4 := (scaled_profile n b 2 (by norm_num; linarith only [hq12])).1
  norm_num at p6 q4
  by_cases hsmall : 48 * (b : ℝ) ≤ (2 : ℝ)^n
  · rw [min_eq_left (by linarith only [hsmall])] at mq
    linarith only [h₁, mq, p6, hpq]
  · rw [min_eq_right (by linarith only [hsmall])] at mq
    linarith only [h₁, p6, hp60, hp, mq, q4]

end
end Trigger
