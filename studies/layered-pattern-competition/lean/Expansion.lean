import Stability
import Geometric

/-! The value has an explicit linear term and a genuinely quadratic remainder. -/
noncomputable section
namespace Layer
variable {t u : ℝ} {l : List ℝ}

theorem upper_stability (ht : 0 ≤ t) (hl : Feasible l) :
    value t l + baseline*damage l ≤ baseline + reverseSlope*t + t*deviation l := by
  have he := base_defect l
  have hf := reverse_deviation l hl.1
  rw [hl.2,one_pow,mul_one] at he
  rw [hl.2,one_pow,mul_one,one_mul,abs_le] at hf
  rw [decomposition]
  linarith [mul_le_mul_of_nonneg_left hf.1 ht]

theorem quadratic_upper (ht : 0 ≤ t) (hl : Feasible l) :
    value t l ≤ baseline + reverseSlope*t + t^2/(4*baseline) := by
  have hd := (strain_nn l hl.1).2.2
  rw [hl.2,one_mul] at hd
  have hs : baseline * deviation l ^ 2 ≤ baseline*damage l :=
    mul_le_mul_of_nonneg_left hd base_pos.le
  have hy : t*deviation l - baseline*deviation l^2 ≤ t^2/(4*baseline) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) base_pos)]
    nlinarith [sq_nonneg (t - 2*baseline*deviation l)]
  linarith [upper_stability ht hl]

def volume (u : ℝ) := (u+2)*(u^2+3*u+3)

def response (u : ℝ) := reverseSlope*(u^2 + (5+s)*u + 12 + 5*s) - 1

theorem volume_pos (hp : 0 < u) : 0 < volume u := by unfold volume;positivity

theorem tilt_identity (u t : ℝ) :
    u*(u+2+t) - (baseline+reverseSlope*t)*volume u =
      -baseline*(s-u)^2*(u+2) + t*(s-u)*response u := by
  unfold baseline volume response reverseSlope
  ring_nf
  simp only [show s^3=3*s by rw [pow_succ,root_sq],root_sq]
  ring

theorem tilt_margin (hl : 3/2 ≤ u) (hu : u ≤ 2) :
    1/4 ≤ response u ∧ baseline*(u+2) ≤ 1 ∧ volume u ≤ 64 := by
  have hb : 1/25 ≤ reverseSlope := by
    unfold reverseSlope
    nlinarith [root_sq,root_lo]
  have hi : 1/4 ≥ baseline := by unfold baseline;linarith [root_hi]
  have hm : 32 ≤ u^2 + (5+s)*u + 12 + 5*s := by
    nlinarith [root_lo,mul_nonneg (sub_nonneg.mpr root_lo) (sub_nonneg.mpr hl)]
  refine ⟨?_,?_,?_⟩
  · unfold response
    linarith [mul_le_mul_of_nonneg_right hb
      (show 0 ≤ u^2 + (5+s)*u + 12 + 5*s by linarith)]
  · linarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ u+2 by linarith)]
  · unfold volume
    have h : u^2 + 3*u + 3 ≤ 13 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ u+2 by linarith)]

theorem quadratic_lower (ht : 0 ≤ t) (ht' : t ≤ 1) {M : ℝ}
    (hM : ∀ l, Feasible l → value t l ≤ M) :
    baseline + reverseSlope*t + t^2/4096 ≤ M := by
  let u := s-t/8
  have hl : 3/2 ≤ u := by unfold u;linarith [root_lo]
  have hu : u ≤ 2 := by unfold u;linarith [root_hi]
  have hp : 0 < u := by linarith
  obtain ⟨h1,h2,h3⟩ := tilt_margin hl hu
  have he := tilt_identity u t
  rw [show s-u=t/8 by unfold u;ring] at he
  have hg := geometric_lower t M hM u hp
  have hq : (1+u)^3 - 1 ≠ 0 := by
    apply ne_of_gt
    nlinarith [pow_pos hp 3,sq_nonneg u]
  have e : (u^2 + t*u*(u/(u+2))) / ((1+u)^3-1) = u*(u+2+t)/volume u := by
    rw [div_eq_div_iff hq (volume_pos hp).ne']
    unfold volume
    field_simp
    ring
  rw [e] at hg
  apply le_trans _ hg
  rw [le_div_iff₀ (volume_pos hp)]
  linarith only [he,mul_le_mul_of_nonneg_left h1 (sq_nonneg t),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg t),mul_le_mul_of_nonneg_left h3 (sq_nonneg t)]

theorem value_expansion (ht : 0 ≤ t) (ht' : t ≤ 1) (h : Global t l) :
    t^2/4096 ≤ value t l - (baseline+reverseSlope*t) ∧
    value t l - (baseline+reverseSlope*t) ≤ t^2/(4*baseline) := by
  constructor <;> linarith [quadratic_upper ht h.1,quadratic_lower ht ht' h.2]

theorem optimizer_stability (ht : 0 ≤ t) (ht' : t ≤ 1) (h : Global t l) :
    deviation l ≤ t/baseline ∧ damage l ≤ (t/baseline)^2 := by
  have h1 := upper_stability ht h.1
  have h2 := quadratic_lower ht ht' h.2
  have h3 := (strain_nn l h.1.1).2.2
  rw [h.1.2,one_mul] at h3
  have h4 : baseline*damage l ≤ t*deviation l := by linarith [sq_nonneg t]
  have he : deviation l ≤ t/baseline := by
    rw [le_div_iff₀ base_pos]
    by_contra! hn
    have hp := mul_lt_mul_of_pos_right hn (show 0 < deviation l by
      by_contra! h0
      exact hn.not_ge ((mul_nonpos_of_nonpos_of_nonneg h0 base_pos.le).trans ht))
    linarith [mul_le_mul_of_nonneg_left h3 base_pos.le]
  refine ⟨he,?_⟩
  apply le_of_mul_le_mul_left _ base_pos
  apply le_trans h4
  convert mul_le_mul_of_nonneg_left he ht using 1
  field_simp [base_pos]
end Layer
