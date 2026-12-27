import Probe

/-! The dense linear inverse and its pointwise response to measurement error. -/
namespace Monge
open Finset

variable {n m : ℕ} {a : Axis n → ℝ} {b : Axis m → ℝ} {h e : ℝ}

def factor (h d : ℝ) : ℝ := h + max 0 (h - |d|)

theorem ramp_pair (hh : 0 ≤ h) (d : ℝ) : ramp h d + ramp h (-d) = factor h d := by
  unfold ramp factor
  rw [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

theorem factor_bounds (hh : 0 ≤ h) (d : ℝ) :
    h ≤ factor h d ∧ factor h d ≤ 2*h := by
  unfold factor
  constructor
  · exact le_add_of_nonneg_right (le_max_left _ _)
  · have : max 0 (h - |d|) ≤ h := max_le hh (sub_le_self h (abs_nonneg _))
    linarith

set_option maxHeartbeats 600000 in
theorem bend_ray (hh : 0 ≤ h) (a : Axis n → ℝ) (b : Axis m → ℝ) (x y : Cut n m) :
    bend (ray a b h y) x = if x = y then factor h (skew a b y) else 0 := by
  simp only [bend, ray, Fin.val_castSucc, Fin.val_succ, Prod.ext_iff, Fin.ext_iff]
  split_ifs <;> first | omega | linarith only [ramp_pair hh (skew a b y)]

theorem diagonalizes (hh : 0 ≤ h) (a : Axis n → ℝ) (b : Axis m → ℝ)
    (w : Cut n m → ℝ) (x : Cut n m) :
    bend (signal a b h w) x = w x * factor h (skew a b x) := by
  unfold signal
  rw [bend_sum (ray a b h) w]
  simp [bend_ray hh]

theorem recover (hh : 0 < h) (a : Axis n → ℝ) (b : Axis m → ℝ)
    (w : Cut n m → ℝ) (x : Cut n m) :
    bend (signal a b h w) x / factor h (skew a b x) = w x := by
  rw [diagonalizes hh.le, mul_div_cancel_right₀ _ (hh.trans_le (factor_bounds hh.le _).1).ne']

theorem bend_noise {U V : Grid n m} (he : ∀ i j, |U i j - V i j| ≤ e) (x : Cut n m) :
    |bend U x - bend V x| ≤ 4 * e := by
  have h₁ := abs_le.mp (he x.1.castSucc x.2.succ)
  have h₂ := abs_le.mp (he x.1.succ x.2.castSucc)
  have h₃ := abs_le.mp (he x.1.castSucc x.2.castSucc)
  have h₄ := abs_le.mp (he x.1.succ x.2.succ)
  unfold bend
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem noisy_recovery {U : Grid n m} {w : Cut n m → ℝ}
    (hh : 0 < h) (he : ∀ i j, |U i j - signal a b h w i j| ≤ e) (x : Cut n m) :
    |bend U x / factor h (skew a b x) - w x| ≤ 4*e / factor h (skew a b x) := by
  have hf := hh.trans_le (factor_bounds hh.le (skew a b x)).1
  have hn := bend_noise he x
  rw [diagonalizes hh.le] at hn
  rw [div_sub' hf.ne', abs_div, abs_of_pos hf, mul_comm (factor h _)]
  exact div_le_div_of_nonneg_right hn hf.le

/-- Independent signed errors at the four adjacent cells attain the bound
for the displayed inverse. The perturbed observations need not be realizable. -/
def checker (e : ℝ) (x : Cut n m) : Grid n m :=
  fun i j => if (i.val ≤ x.1.val ↔ j.val ≤ x.2.val) then -e else e

theorem noise_sharp (a : Axis n → ℝ) (b : Axis m → ℝ) (w : Cut n m → ℝ)
    (hh : 0 < h) (he : 0 ≤ e) (x : Cut n m) :
    ∃ U : Grid n m, (∀ i j, |U i j - signal a b h w i j| ≤ e) ∧
      |bend U x / factor h (skew a b x) - w x| = 4*e / factor h (skew a b x) := by
  let V := signal a b h w
  have hf := hh.trans_le (factor_bounds hh.le (skew a b x)).1
  refine ⟨V + checker e x, ?_, ?_⟩
  · intro i j
    change |V i j + checker e x i j - V i j| ≤ e
    rw [add_sub_cancel_left]
    unfold checker
    split <;> simp [abs_of_nonneg he]
  · have hb : bend (V + checker e x) x = bend V x + 4*e := by
      simp [bend, checker]
      ring
    have hv : bend V x = w x * factor h (skew a b x) := diagonalizes hh.le a b w x
    rw [hb, hv, add_div, mul_div_cancel_right₀ _ hf.ne', add_sub_cancel_left,
      abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) he) hf.le)]

end Monge
