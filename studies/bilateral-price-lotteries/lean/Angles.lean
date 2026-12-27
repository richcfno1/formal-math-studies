import Obstructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! A change of coordinates turns every two-edge constraint into a
uniform angular increment bound. -/

namespace Trade
open Finset
noncomputable section

variable {m n i j k : ℕ} {p q : ℕ → ℝ} {R : ℝ}
open Real

def level (t : ℝ) := (1+t^2)/4
def angle (t x : ℝ) := arctan ((2*x-1)/t)
def halfStep (m : ℕ) := π / (2*(m+1 : ℝ))
def barrier (m : ℕ) := level (tan (halfStep m))

variable {t x y : ℝ}

theorem angle_mono (ht : 0 < t) : StrictMono (angle t) := by
  intro x y h
  rw [angle,angle,arctan_lt_arctan_iff,div_lt_div_iff_of_pos_right ht]
  linarith

theorem angle_zero (ht : 0 < t) : angle t 0 = arctan t - π/2 := by
  rw [angle, mul_zero, zero_sub,neg_div,one_div,arctan_neg,arctan_inv_of_pos ht]
  ring

theorem angle_one (ht : 0 < t) : angle t 1 = π/2 - arctan t := by
  rw [angle,show (2:ℝ)*1-1=1 by norm_num,one_div,arctan_inv_of_pos ht]

def scale (t x y : ℝ) :=
  cos (arctan t)^2 * cos (angle t y) * cos (angle t x) * (8/t)

theorem scale_pos (ht : 0 < t) (x y : ℝ) : 0 < scale t x y := by
  unfold scale angle
  exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos (cos_arctan_pos _))
    (cos_arctan_pos _)) (cos_arctan_pos _)) (by positivity)

theorem sin_identity (ht : 0 < t) (x y : ℝ) :
    sin (2*arctan t - (angle t y - angle t x)) =
      scale t x y * (level t * (1-x+y) - (1-x)*y) := by
  have e (z : ℝ) : sin (arctan z) = z * cos (arctan z) := by
    rw [sin_arctan,cos_arctan]
    ring
  rw [two_mul,sin_sub,sin_add,cos_add,sin_sub,cos_sub]
  simp only [scale,level,angle,e]
  field_simp
  ring

theorem angle_step (ht : 0 < t) (hxy : x ≤ y) :
    (1-x)*y ≤ level t * (1-x+y) ↔ angle t y - angle t x ≤ 2*arctan t := by
  have h1 : -(π/2) < angle t x := neg_pi_div_two_lt_arctan _
  have h2 : angle t y < π/2 := arctan_lt_pi_div_two _
  have h3 := (angle_mono ht).monotone hxy
  have h4 := arctan_pos.mpr ht
  have h5 := arctan_lt_pi_div_two t
  rw [← sub_nonneg,← mul_nonneg_iff_of_pos_left (scale_pos ht x y),← sin_identity ht]
  constructor
  · intro h
    by_contra! hr
    exact (not_lt.mpr h) (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
  exact fun h => sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

theorem angle_tight (ht : 0 < t) (he : angle t y - angle t x = 2*arctan t) :
    (1-x)*y = level t * (1-x+y) := by
  have h := sin_identity ht x y
  rw [he,sub_self,sin_zero] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (scale_pos ht x y).ne')).symm

theorem half_bounds (hm : 0 < m) : 0 < halfStep m ∧ halfStep m < π/2 := by
  unfold halfStep
  have h1 := pi_pos
  constructor
  · positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos h1 (show (0:ℝ) < m by positivity)]

theorem half_tan_pos (hm : 0 < m) : 0 < tan (halfStep m) :=
  tan_pos_of_pos_of_lt_pi_div_two (half_bounds hm).1 (half_bounds hm).2

theorem half_atan (hm : 0 < m) : arctan (tan (halfStep m)) = halfStep m :=
  arctan_tan (by linarith [(half_bounds hm).1,pi_pos]) (half_bounds hm).2

theorem half_eq (m : ℕ) : 2*((m:ℝ)+1)*halfStep m = π :=
  mul_div_cancel₀ _ (by positivity)

theorem angular_sum (h : Grid m q) (ht : 0 < t) (h2 : Two m q (level t))
    (hij : i ≤ j) (hj : j ≤ m) :
    angle t (q j) - angle t (q i) ≤ ((j:ℝ) - i) * (2*arctan t) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have hx := (angle_step ht (h.mono (Nat.le_succ j) hj)).mp (h2 _ hj)
    rw [Nat.cast_add_one]
    linarith only [hx,ih (by omega)]

theorem angular_lower (h : Grid m q) (ht : 0 < t) (h2 : Two m q (level t)) :
    halfStep m ≤ arctan t := by
  have he := angular_sum h ht h2 (Nat.zero_le m) le_rfl
  rw [h.zero,h.one,angle_zero ht,angle_one ht,Nat.cast_zero] at he
  rw [halfStep,div_le_iff₀ (by positivity)]
  linarith

theorem price_barrier (h : Grid m q) (hd : Design m q R) :
    barrier m ≤ R := by
  obtain ⟨p,hp,hc⟩ := hd
  have he := (hc.cuts hp h).strict hp h
  let t := Real.sqrt (4*R-1)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have hr : R = level t := by
    rw [level,show t^2 = 4*R-1 by exact Real.sq_sqrt (by linarith)]
    ring
  have h2 := ((design_iff h).mp ⟨p,hp,hc⟩).2.1
  rw [hr] at h2 ⊢
  have hle := angular_lower h ht h2
  have hs := half_atan h.pos
  have hl := arctan_le_arctan_iff.mp (hs.trans_le hle)
  unfold barrier level
  nlinarith [half_tan_pos h.pos]

def target (m : ℕ) (i : ℕ) : ℝ := (2*i-(m:ℝ))*halfStep m

def angular (m i : ℕ) := (1 + tan (halfStep m) * tan (target m i))/2

theorem target_zero (m : ℕ) : target m 0 = halfStep m - π/2 := by
  unfold target
  rw [Nat.cast_zero]
  linarith [half_eq m]

theorem target_end (m : ℕ) : target m m = π/2 - halfStep m := by
  unfold target
  linarith [half_eq m]

theorem target_mono (hm : 0 < m) : Monotone (target m) := by
  intro i j hij
  apply mul_le_mul_of_nonneg_right _ (half_bounds hm).1.le
  linarith [show (i:ℝ) ≤ j by exact_mod_cast hij]

theorem target_diff (m i : ℕ) : target m (i+1) - target m i = 2 * halfStep m := by
  unfold target
  rw [Nat.cast_add_one]
  ring

theorem angle_target (hm : 0 < m) (hi : i ≤ m) :
    angle (tan (halfStep m)) (angular m i) = target m i := by
  have hp := half_tan_pos hm
  rw [angle,angular,show (2*((1 + tan (halfStep m) * tan (target m i))/2)-1) /
    tan (halfStep m) = tan (target m i) by field_simp; ring]
  apply arctan_tan
  · linarith only [target_zero m,target_mono hm (Nat.zero_le i),(half_bounds hm).1]
  linarith only [target_end m,target_mono hm hi,(half_bounds hm).1]

theorem angular_grid (hm : 0 < m) : Grid m (angular m) := by
  have ht := half_tan_pos hm
  constructor
  · apply (angle_mono ht).injective
    rw [angle_target hm (Nat.zero_le m),target_zero,angle_zero ht,half_atan hm]
  · apply (angle_mono ht).injective
    rw [angle_target hm le_rfl,target_end,angle_one ht,half_atan hm]
  intro i j hij hj
  apply (angle_mono ht).le_iff_le.mp
  rw [angle_target hm (hij.trans hj),angle_target hm hj]
  exact target_mono hm hij

theorem angular_two (hm : 0 < m) : Two m (angular m) (barrier m) := by
  intro i hi
  have h := angular_grid hm
  rw [barrier,angle_step (half_tan_pos hm) (h.mono (Nat.le_succ i) hi),
    angle_target hm hi,angle_target hm hi.le,target_diff,half_atan hm]

theorem angular_stability (h : Grid m q) (ht : 0 < t) (h2 : Two m q (level t)) (hi : i ≤ m) :
    |angle t (q i) - (2*i-(m : ℝ))*arctan t| ≤ (m+1 : ℝ)*(arctan t - halfStep m) := by
  have h1 := angular_sum h ht h2 (Nat.zero_le i) hi
  have h3 := angular_sum h ht h2 hi le_rfl
  rw [h.zero,angle_zero ht,Nat.cast_zero] at h1
  rw [h.one,angle_one ht] at h3
  rw [abs_le]
  constructor <;> linarith [half_eq m]

theorem unique_two (h : Grid m q) (h2 : Two m q (barrier m)) (hi : i ≤ m) :
    q i = angular m i := by
  have ht := half_tan_pos h.pos
  have hs := angular_stability h ht h2 hi
  rw [half_atan h.pos,sub_self,mul_zero,abs_nonpos_iff,sub_eq_zero] at hs
  apply (angle_mono ht).injective
  rw [angle_target h.pos hi]
  exact hs
theorem barrier_bounds (hm : 0 < m) : 1/4 < barrier m ∧ barrier m ≤ 1/2 := by
  have he : halfStep m ≤ π/4 := by
    rw [halfStep,div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [pi_pos]
  have hx := arctan_le_arctan_iff.mp ((half_atan hm).trans_le (he.trans_eq arctan_one.symm))
  unfold barrier level
  constructor <;> nlinarith [half_tan_pos hm]

theorem barrier_small (hm : 3 ≤ m) : barrier m < 1/3 := by
  have hh : 0 < m := by omega
  have he : halfStep m < π/6 := by
    rw [halfStep,div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (3:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [pi_pos]
  have hx := arctan_lt_arctan_iff.mp ((half_atan hh).trans_lt
    (he.trans_eq arctan_inv_sqrt_three.symm))
  have heq : (Real.sqrt 3)⁻¹ ^ 2 = 1/3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num),one_div]
  unfold barrier level
  nlinarith [half_tan_pos hh]

theorem forced_boundary (h : Grid m q) (h2 : Two m q (barrier m)) :
    (1 - barrier m)*q 1 = barrier m ∧ (1 - barrier m)*(1-q (m-1)) = barrier m := by
  have ht := half_tan_pos h.pos
  have eq (i : ℕ) (hi : i < m) : (1-q i)*q (i+1) =
      barrier m * (1-q i+q (i+1)) := by
    apply angle_tight ht
    rw [unique_two h h2 hi.le, unique_two h h2 hi,angle_target h.pos hi,
      angle_target h.pos hi.le,target_diff,half_atan h.pos]
  have h1 := eq 0 h.pos
  rw [h.zero] at h1
  have hm := h.pos
  have h3 := eq (m-1) (by omega)
  rw [Nat.sub_add_cancel hm,h.one] at h3
  constructor <;> linarith

/-- The endpoint atoms of the unique angular grid obstruct a three-edge path. -/
theorem strict_barrier (hm : 3 ≤ m) (h : Grid m q) (hd : Design m q R) :
    barrier m < R := by
  apply (price_barrier h hd).lt_of_ne
  intro he
  subst R
  obtain ⟨hr,h2,h3⟩ := (design_iff h).mp hd
  obtain ⟨hx,hy⟩ := forced_boundary h h2
  have hc := barrier_small hm
  have hu := h3 1 m one_pos (by omega) le_rfl
  have h1 := step_mul h (by linarith : 0 ≤ barrier m) (show 0 < 1 by decide) (by omega)
  have h2' := step_mul h (by linarith : 0 ≤ barrier m) (show 1 < m by omega) (by omega)
  have h3' := step_mul h (by linarith : 0 ≤ barrier m) (show m < m+1 by omega) le_rfl
  simp only [miss,Nat.add_sub_cancel,Nat.sub_self,h.zero,h.one] at h1 h2' h3'
  have hb : 2 * step q (barrier m) 1 m ≤ 1-barrier m := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < barrier m)
    linarith only [mul_le_mul_of_nonneg_right h2' (show 0 ≤ 1-barrier m by linarith),
      congrArg (· * step q (barrier m) 1 m) hx,congrArg (· * step q (barrier m) 1 m) hy]
  linarith only [hu,h1,h3',hb,hc]

end
end Trade
