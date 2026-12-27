import Correction

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock
variable {n k : ℕ} {s r w : ℝ} {x : Fin n → ℝ}

def sample : ℝ := 24839/50000
def turnDiff := 2 * arcsin (2*sample-1/2) - arcsin (1/2)

theorem small_angle {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1/2) :
    0 ≤ arcsin x ∧ arcsin x ≤ π/6 := by
  have he : arcsin (1/2) = π/6 :=
    arcsin_eq_of_sin_eq sin_pi_div_six ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  exact ⟨arcsin_nonneg.mpr h,(arcsin_le_arcsin hx).trans he.le⟩

theorem sample_diff : 48705/100000 < sin turnDiff ∧ sin turnDiff < 48715/100000 := by
  let v := 2*sample-1/2
  have hv : 0 < v := by norm_num [v,sample]
  have hv' : v ≤ 1 := by norm_num [v,sample]
  have hs : 0 ≤ 1-v^2 := by norm_num [v,sample]
  let a := 2*v*√(1-v^2)*√(1-(1/2:ℝ)^2)
  have hp : 0 ≤ a := by
    have hh : 0 ≤ 1-(1/2:ℝ)^2 := by norm_num
    unfold a
    positivity
  have he : a^2 = (2*v)^2 * (1-v^2) * (1-(1/2:ℝ)^2) := by
    unfold a
    rw [mul_pow, mul_pow, sq_sqrt hs, sq_sqrt (by norm_num)]
  have hq : sin turnDiff = a - (2*(1-v^2)-1)*(1/2) := by
    change sin (2 * arcsin v - arcsin (1/2)) = _
    rw [sin_sub,sin_two_mul,cos_two_mul,cos_arcsin,cos_arcsin,
      sin_arcsin (by linarith : -1 ≤ v) hv',sin_arcsin (by norm_num) (by norm_num), sq_sqrt hs]
  rw [hq,lt_sub_iff_add_lt,sub_lt_iff_lt_add]
  constructor
  · rw [← sq_lt_sq₀ (by norm_num [v,sample]) hp, he]
    norm_num [v,sample]
  · rw [← sq_lt_sq₀ hp (by norm_num [v,sample]), he]
    norm_num [v,sample]

theorem sample_comparison :
    2 * arcsin (1/2-sample/2) < turnDiff ∧
    turnDiff < 3 * arcsin (1/2-2*sample/3) := by
  have hv := small_angle (x := 2*sample-1/2) (by norm_num [sample]) (by norm_num [sample])
  have hz := small_angle (x := 1/2-sample/2) (by norm_num [sample]) (by norm_num [sample])
  have hw := small_angle (x := 1/2-2*sample/3) (by norm_num [sample]) (by norm_num [sample])
  have hs := small_angle (x := 1/2) (by norm_num) le_rfl
  have hd : turnDiff ∈ Set.Icc (-(π/2)) (π/2) := by
    unfold turnDiff
    constructor <;> linarith [pi_pos]
  constructor
  · apply (strictMonoOn_sin.lt_iff_lt (by constructor <;> linarith [pi_pos]) hd).mp
    apply lt_trans _ sample_diff.1
    rw [sin_two_mul, sin_arcsin (by norm_num [sample]) (by norm_num [sample]), cos_arcsin]
    have h : 0 ≤ (1/2-sample/2) := by norm_num [sample]
    rw [← sq_lt_sq₀ (by positivity) (by norm_num), mul_pow, sq_sqrt (by norm_num [sample])]
    norm_num [sample]
  · apply (strictMonoOn_sin.lt_iff_lt hd (by constructor <;> linarith [pi_pos])).mp
    apply lt_trans sample_diff.2
    rw [sin_three_mul, sin_arcsin (by norm_num [sample]) (by norm_num [sample])]
    norm_num [sample]

theorem five_six :
    ¬ Robust 5 (1/2) sample 0 ∧ Robust 6 (1/2) sample 0 := by
  have hh : 0 ≤ sample := by norm_num [sample]
  have hu : sample ≤ 1/2 := by norm_num [sample]
  have hq : score 5 2 (1/2) sample < 0 ∧ 0 < score 6 2 (1/2) sample := by
    obtain ⟨ha,hb⟩ := sample_comparison
    unfold turnDiff at ha hb
    unfold score value level tip
    rw [show 1/2-2*sample = -(2*sample-1/2) by ring, arcsin_neg]
    norm_num
    rw [show sample * (1/2) = sample/2 by ring, show sample*(2/3) = 2*sample/3 by ring]
    constructor <;> linarith
  rw [robust_iff (by decide : 3 ≤ 5) (by norm_num) hh hu,
    robust_iff (by decide : 3 ≤ 6) (by norm_num) hh hu, abs_zero]
  refine ⟨fun h => hq.1.not_ge (h 2 (by decide)),fun k hk => ?_⟩
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have hg := score_gain (n := 6) (by decide) hk (by norm_num : (1/2:ℝ) ≤ 1) hh hu le_rfl
  have hle : score 6 k (1/2) (1/2) ≤ score 6 k (1/2) sample := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) 6) (sub_nonneg.mpr hu)]
  rcases h with rfl|rfl|rfl|rfl
  · exact (zero_test_pos (by decide) (by norm_num) (by norm_num)).le.trans hle
  · exact (symmetric_test (by decide) _).ge.trans hle
  · exact hq.2.le
  · exact (half_test (by decide) _).ge.trans hle

end PhaseLock
