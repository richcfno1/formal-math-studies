import Peak
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Local slack controls a squared distance between successive ratios. -/

noncomputable section
namespace RecordLaw

variable {B m x a r z : ℝ} {t : ℕ} {L : Law}

def baseCost (a r : ℝ) := (1 - a) * r / (r - a)
def slope (a r : ℝ) := a / (r - a)

def loss (a r m z : ℝ) :=
  Real.log (factor a m z) - Real.log (baseCost a r) - slope a r * Real.log (r*m/z)

def deviation (r : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | m, z :: p => (Real.sqrt (r*m/z) - 1)^2 + deviation r z p

theorem base_pos (ha : a < 1) (hr : 1 ≤ r) : 0 < baseCost a r :=
  div_pos (mul_pos (sub_pos.mpr ha) (zero_lt_one.trans_le hr)) (sub_pos.mpr (ha.trans_le hr))

theorem slope_pos (a0 : 0 < a) (ha : a < 1) (hr : 1 ≤ r) : 0 < slope a r :=
  div_pos a0 (sub_pos.mpr (ha.trans_le hr))

theorem sqrt_slack {u : ℝ} (hu : 0 < u) :
    (Real.sqrt u - 1)^2 ≤ u - 1 - Real.log u := by
  have e := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)
  rw [Real.log_sqrt hu.le] at e
  nlinarith [Real.sq_sqrt hu.le]

theorem local_loss (a0 : 0 < a) (ha : a < 1) (hr : 1 ≤ r) (hm : 0 < m) (lo : m ≤ z) :
    slope a r * (Real.sqrt (r*m/z) - 1)^2 ≤ loss a r m z := by
  have b := base_pos ha hr
  have c := factor_pos ha hm lo
  have r0 := zero_lt_one.trans_le hr
  have z0 := hm.trans_le lo
  have d := sub_pos.mpr (ha.trans_le hr)
  have e := sub_pos.mpr ((mul_lt_of_lt_one_left hm ha).trans_le lo)
  have h1 := sub_pos.mpr ha
  have j := Real.log_le_sub_one_of_pos (div_pos b c)
  rw [Real.log_div b.ne' c.ne'] at j
  have balance : baseCost a r / factor a m z - 1 = -slope a r * (r*m/z - 1) := by
    unfold baseCost factor slope
    field_simp
    ring
  rw [balance] at j
  unfold loss
  have v := mul_le_mul_of_nonneg_left (sqrt_slack (div_pos (mul_pos r0 hm) z0))
    (slope_pos a0 ha hr).le
  linarith

theorem deviation_nonneg (r m : ℝ) (p : List ℝ) : 0 ≤ deviation r m p := by
  induction p generalizing m with
  | nil => exact le_rfl
  | cons z p ih => exact add_nonneg (sq_nonneg _) (ih z)

def geometric (r : ℝ) : ℝ → ℕ → List ℝ
  | _, 0 => []
  | m, n+1 => r*m :: geometric r (r*m) n

theorem deviation_zero (hr : 1 ≤ r) (hm : 0 < m) {p} (v : Plan B m p)
    (e : deviation r m p = 0) : p = geometric r m p.length := by
  induction p generalizing m with
  | nil => rfl
  | cons z p ih =>
    obtain ⟨lo, _, vp⟩ := v
    have z0 := hm.trans_le lo
    rw [deviation] at e
    obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (deviation_nonneg r z p)).mp e
    have u := div_pos (mul_pos (zero_lt_one.trans_le hr) hm) z0
    have w : Real.sqrt (r*m/z) = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp e1)
    have eq : r*m = z := (div_eq_one_iff_eq z0.ne').mp (by
      rw [← Real.sq_sqrt u.le, w, one_pow])
    rw [List.length_cons, geometric, eq, ← ih z0 vp e2]

end RecordLaw
