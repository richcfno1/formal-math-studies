import Discriminant

/-! The phase change at six observations. The expansions are identities over the reals. -/

noncomputable section
namespace Ancillary

def transition (t : ℝ) : ℝ :=
  86 - 268*t - 1438*t^2 - 1484*t^3 - 502*t^4 + 38*t^5 + 63*t^6 + 14*t^7 + t^8

theorem size_4 {t : ℝ} (ht : 0 ≤ t) : passes 4 t := by
  have v : 0 < second 4 t := by
    rw [show second 4 t = 60 + 180*t + 208*t^2 + 124*t^3 + 45*t^4 + 10*t^5 + t^6 by unfold second; ring]
    positivity
  have b : 0 < denom t - 4*first 4 t - second 4 t := by
    rw [show denom t - 4*first 4 t - second 4 t =
      180 + 540*t + 524*t^2 + 264*t^3 + 72*t^4 + 8*t^5 by unfold first second denom; ring]
    positivity
  have w := passes_iff (n := 4) (by decide) ht
  norm_num at w
  rw [w v (sub_pos.mp b), show disc 4 (first 4 t) (second 4 t) (denom t) =
    48240 + 174240*t + 269712*t^2 + 246432*t^3 + 145584*t^4 + 55680*t^5 + 13152*t^6 + 1728*t^7 + 96*t^8 by
      unfold disc first second denom
      ring]
  positivity

theorem size_5 {t : ℝ} (ht : 0 ≤ t) : passes 5 t := by
  have v : 0 < second 5 t := by
    rw [show second 5 t = 136 + 368*t + 353*t^2 + 152*t^3 + 38*t^4 + 8*t^5 + t^6 by unfold second; ring]
    positivity
  have b : 0 < denom t - 5*first 5 t - second 5 t := by
    rw [show denom t - 5*first 5 t - second 5 t =
      160 + 640*t + 490*t^2 + 214*t^3 + 70*t^4 + 10*t^5 by unfold first second denom; ring]
    positivity
  have w := passes_iff (n := 5) (by decide) ht
  norm_num at w
  rw [w v (sub_pos.mp b), show disc 5 (first 5 t) (second 5 t) (denom t) =
    126720 + 337920*t + 326400*t^2 + 285120*t^3 + 260640*t^4 + 152640*t^5 + 48384*t^6 + 7680*t^7 + 480*t^8 by
      unfold disc first second denom
      ring]
  positivity

theorem size_6 {t : ℝ} (ht : 0 ≤ t) : passes 6 t ↔ 0 ≤ transition t := by
  have v : 0 < second 6 t := by
    rw [show second 6 t = 264 + 696*t + 628*t^2 + 228*t^3 + 37*t^4 + 6*t^5 + t^6 by unfold second; ring]
    positivity
  have b : 0 < denom t - 6*first 6 t - second 6 t := by
    rw [show denom t - 6*first 6 t - second 6 t =
      168 + 984*t + 552*t^2 + 144*t^3 + 60*t^4 + 12*t^5 by unfold first second denom; ring]
    positivity
  have w := passes_iff (n := 6) (by decide) ht
  norm_num at w
  rw [w v (sub_pos.mp b), show disc 6 (first 6 t) (second 6 t) (denom t) =
    1440 * transition t by
      unfold disc first second denom transition
      ring]
  constructor <;> intro h <;> linarith

theorem size_large {n : ℕ} (hn : 7 ≤ n) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ¬ passes n t := by
  let y := (n : ℝ) - 7
  have g : 0 ≤ y := sub_nonneg.mpr (by exact_mod_cast hn)
  have a : t^3 ≤ t^2 := by nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg t)]
  have b : t^4 ≤ t^3 := by nlinarith [mul_le_mul_of_nonneg_right hu (pow_nonneg ht 3)]
  have c : -12 - 228*t - 101*t^2 + 14*t^3 + 7*t^4 < 0 := by nlinarith
  have d : -38 - 174*t - 101*t^2 - 12*t^3 + t^4 ≤ 0 := by nlinarith
  have e : 0 ≤ 2 + 18*t + 12*t^2 + 2*t^3 := by positivity
  have z : first n t = (-12 - 228*t - 101*t^2 + 14*t^3 + 7*t^4) +
      y*(-38 - 174*t - 101*t^2 - 12*t^3 + t^4) - y^2*(2 + 18*t + 12*t^2 + 2*t^3) := by
    unfold y first
    ring
  have neg : first n t < 0 := by
    rw [z]
    linarith [mul_nonpos_of_nonneg_of_nonpos g d, mul_nonneg (sq_nonneg y) e]
  exact fun h => (div_neg_of_neg_of_pos neg (denom_pos ht)).not_ge h.1

end Ancillary
