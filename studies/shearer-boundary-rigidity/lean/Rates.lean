import EnvelopeLog

/-!
# Error bounds on the logarithmic scale

The universal lower bounds use the same width optimization for real and
complex roots. The upper construction always supplies a real root.
-/

open Real
open scoped Classical
noncomputable section
namespace Shearer

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {b g : ℝ} {z : ℂ} {n : ℕ}

theorem modulus_envelope (hc : G.Connected) (hb : First G b) (hz : I G z = 0) (hne : z ≠ b) :
    let m := Fintype.card V
    1 ≤ 36 * (m:ℝ)^3 * (12*(m:ℝ))^3 * 12^m * envelope m * (‖z‖ - b) := by
  obtain ⟨i,j,hd⟩ := longest hc
  have he := complex_separation hc hd hb hz hne
  have hcost := one_le_pow₀ (width_cost hc hb i j) (n := G.dist i j + 3)
  rw [mul_pow] at hcost
  have h₁ := hcost.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h₂ := charge_width ((order_distance hc i j).trans (Nat.sub_le _ _))
  have hpos := sub_pos.mpr (hb.2.2 z hz hne)
  exact h₁.trans ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans (le_of_eq (by ring)))

theorem log_cost (hn : 32 ≤ n) (hg : 0 < g)
    (h : 1 ≤ 36 * (n:ℝ)^3 * (12*(n:ℝ))^3 * 12^n * envelope n * g) :
    -log g ≤ centre n + 12*n := by
  have hn' : (32:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have he := zero_lt_one.trans_le (envelope_pos n)
  have h1 := log_nonneg h
  repeat rw [log_mul (by positivity) (by positivity)] at h1
  simp only [log_pow, Nat.cast_ofNat] at h1
  rw [log_mul (by positivity) (by positivity)] at h1
  have h12 : log 12 ≤ 5 := by
    rw [show (12:ℝ) = 3*4 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have h36 : log 36 ≤ 7 := by
    rw [show (36:ℝ) = 3*12 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [h12, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith only [h1, (log_envelope hn).2, hn', log_le_sub_one_of_pos hn0, h12,
    h36, mul_le_mul_of_nonneg_left h12 hn0.le]

theorem modulus_rate (hc : G.Connected) (hb : First G b) (hz : I G z = 0) (hne : z ≠ b)
    (hn : 32 ≤ Fintype.card V) :
    -log (‖z‖ - b) ≤ centre (Fintype.card V) + 12 * Fintype.card V :=
  log_cost hn (sub_pos.mpr (hb.2.2 z hz hne)) (modulus_envelope hc hb hz hne)

theorem gap_pos (hg : RealGap n g) : 0 < g := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_,rfl⟩ := hg
  exact sub_pos.mpr h

theorem squared_cost (hn : 32 ≤ n) (hg : 0 < g)
    (hl : 1 ≤ 4 * (n:ℝ)^2 * (12*(n:ℝ))^3 * 12^n * envelope n * g^2) :
    -(2 * log g) ≤ centre n + 12*n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  have he := zero_lt_one.trans_le (envelope_pos n)
  have h : 1 ≤ 36 * (n:ℝ)^3 * (12*(n:ℝ))^3 * 12^n * envelope n * g^2 := by
    refine hl.trans ?_
    have h1 : 4 * (n:ℝ)^2 ≤ 36 * (n:ℝ)^3 := mul_le_mul (by norm_num)
      (pow_le_pow_right₀ hn' (by decide)) (by positivity) (by norm_num)
    gcongr
  have hm := log_cost hn (sq_pos_of_pos hg) h
  rwa [log_pow, Nat.cast_ofNat] at hm

theorem real_rate_lower (hn : 32 ≤ n) (hg : RealGap n g) :
    -(2 * log g) ≤ centre n + 12*n :=
  squared_cost hn (gap_pos hg) (envelope_lower hg)

theorem plane_rate (hc : G.Connected) (hb : First G b) (hz : I G z = 0) (hne : z ≠ b)
    (hn : 32 ≤ Fintype.card V) :
    -(2 * log ‖z-b‖) ≤ centre (Fintype.card V) + 12 * Fintype.card V :=
  squared_cost hn (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (plane_envelope hc hb hz hne)

theorem real_rate_upper (hn : 32 ≤ n) :
    ∃ g, RealGap n g ∧ centre n - 12*n ≤ -(2 * log g) := by
  obtain ⟨g,hg,he⟩ := envelope_upper hn
  refine ⟨g,hg,?_⟩
  have hp := zero_lt_one.trans_le (envelope_pos n)
  have hg0 := gap_pos hg
  have h := log_le_log (mul_pos hp (sq_pos_of_pos hg0)) he
  repeat rw [log_mul (by positivity) (by positivity)] at h
  simp only [log_pow, Nat.cast_ofNat] at h
  have hn' : (32:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [h, (log_envelope hn).1, hn',
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3))
      (Nat.cast_nonneg n)]

end Shearer
