import Moments

/-! # Moment bounds and the two extremal tails -/

noncomputable section
namespace Renewal

def full : Mask := fun _ => true
def blank : Mask := fun _ => false

variable {q : ℝ}

theorem full_mass (h : Plastic q) : moment q full 0 = 1 + 2*q + q^2 := by
  have hs := moment_zero_step h full
  change moment q full 0 = q * (1 + moment q full 0) at hs
  apply mul_left_cancel₀ (sub_pos.mpr (plastic_lt h)).ne'
  linarith only [hs, h.2]

theorem blank_moment (q : ℝ) (k : ℕ) : moment q blank k = 0 := by
  simp [moment, term, bit, blank]

theorem moment_le_full (h : Plastic q) (a : Mask) (k : ℕ) :
    moment q a k ≤ moment q full k := by
  refine (term_summable h a k).tsum_le_tsum ?_ (term_summable h full k)
  intro i
  apply mul_le_mul_of_nonneg_left (bit_range a i).2
  exact mul_nonneg (by positivity) (pow_nonneg h.1.le _)

theorem full_caps (h : Plastic q) :
    moment q full 1 ≤ 1258/100 ∧ moment q full 2 ≤ 902/10 := by
  have h0 : moment q full 0 ≤ 3082/1000 := by
    have he := moment_zero_step h full
    change moment q full 0 = q * (1 + moment q full 0) at he
    have hq : q ≤ 151/200 := by linarith [(plastic_bracket h).2]
    linarith only [he, mul_le_mul_of_nonneg_right hq
      (add_nonneg zero_le_one (moment_nonneg h full 0))]
  have h1 : moment q full 1 ≤ 1258/100 := by
    have he := moment_one_step h full
    change moment q full 1 = moment q full 0 + q * moment q full 1 at he
    have hq : q ≤ 151/200 := by linarith [(plastic_bracket h).2]
    linarith only [he, h0, mul_le_mul_of_nonneg_right hq (moment_nonneg h full 1)]
  have he := moment_two_step h full
  change moment q full 2 = moment q full 0 + q * (2*moment q full 1 + moment q full 2) at he
  have hq : q ≤ 151/200 := by linarith [(plastic_bracket h).2]
  refine ⟨h1, ?_⟩
  linarith only [he, h0, h1, mul_le_mul_of_nonneg_right hq
    (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (moment_nonneg h full 1))
      (moment_nonneg h full 2))]

theorem delta_cap (h : Plastic q) (a b : Mask) (k : ℕ) :
    |delta q a b k| ≤ moment q full k := by
  rw [delta, abs_le]
  constructor <;> linarith only [moment_le_full h a k, moment_le_full h b k,
    moment_nonneg h a k, moment_nonneg h b k]

theorem zero_tail (h : Plastic q) {a : Mask} (hz : moment q a 0 = 0) : a = blank := by
  funext i
  have hle := (term_summable h a 0).le_tsum i (fun j _ => term_nonneg h a 0 j)
  change term q a 0 i ≤ moment q a 0 at hle
  rw [hz] at hle
  cases ha : a i
  · rfl
  simp [term, bit, ha] at hle
  exact (hle.not_gt (pow_pos h.1 _)).elim

theorem maximal_tail (h : Plastic q) {a : Mask}
    (hz : moment q a 0 = 1 + 2*q + q^2) : a = full := by
  funext i
  have hs := (term_summable h full 0).sub (term_summable h a 0)
  have hle := hs.le_tsum i (fun j _ => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (bit_range a j).2
      (mul_nonneg (by positivity) (pow_nonneg h.1.le _))))
  rw [(term_summable h full 0).tsum_sub (term_summable h a 0)] at hle
  change term q full 0 i - term q a 0 i ≤ moment q full 0 - moment q a 0 at hle
  rw [hz, full_mass h, sub_self] at hle
  cases ha : a i
  · simp [term, bit, ha, full] at hle
    exact (hle.not_gt (pow_pos h.1 _)).elim
  rfl

end Renewal
