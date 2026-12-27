import Recurrence

/-! Uniform perturbations of the actual tent coefficients. -/

noncomputable section
namespace Tent

def drift (r p x : ℝ) : ℝ := ∑' i, r^i * |orbit p i - orbit x i|

def Box (r d : ℝ) (a : Weights) : Prop := ∀ i, |a i| ≤ d*r^i

def tilt (a : Weights) (x : ℝ) : ℝ := ∑' i, a i * orbit x i

def Stable (b : Weights) (r p d : ℝ) : Prop :=
  ∀ a, Box r d a → ∀ x, UnitPt x →
    score b p x + tilt a x ≤ score b p p + tilt a p

def hostile (r p x d : ℝ) (i : ℕ) : ℝ :=
  if orbit p i ≤ orbit x i then d*r^i else -(d*r^i)

variable {r d p x : ℝ} {a b : Weights}

theorem drift_sum (hr : Discount r) (hp : UnitPt p) (hx : UnitPt x) :
    Summable (fun n => r^n * |orbit p n - orbit x n|) := by
  have := hr.1
  apply Summable.of_nonneg_of_le _ _ (geometric hr)
  · intro i; positivity
  exact fun i => mul_le_of_le_one_right (pow_nonneg hr.1.le i)
    (distance_max (orbit_unit hp _) (orbit_unit hx _))

theorem drift_step (hr : Discount r) (hp : UnitPt p) (hx : UnitPt x) :
    drift r p x = |p-x| + r*drift r (fold p) (fold x) := by
  unfold drift
  rw [(drift_sum hr hp hx).tsum_eq_zero_add,← tsum_mul_left]
  simp only [orbit, pow_zero,one_mul]
  congr 1
  apply tsum_congr
  intro i
  change _ * |orbit p (i+1)-orbit x (i+1)| = _
  rw [advance,advance,pow_succ]
  ring

theorem balance (hr : Discount r) (hp : UnitPt p) (hx : UnitPt x) :
    (2*r-1)*drift r p x + |p-x| ≤ r*energy r p x := by
  have hs := drift_sum hr hp hx
  have ht := drift_sum hr (fold_unit hp) (fold_unit hx)
  have he := energy_sum hr p hx
  have hh := (hs.mul_left 2).tsum_le_tsum (g := fun i =>
    r^i * loss (orbit p i) (orbit x i) +
    r^i * |orbit (fold p) i - orbit (fold x) i|) (by
      intro i
      rw [← advance,← advance]
      have hy := mul_le_mul_of_nonneg_left (distance_step (orbit p i) (orbit_unit hx i))
        (pow_nonneg hr.1.le i)
      simp only [orbit] at *
      linarith only [hy]) (he.add ht)
  rw [tsum_mul_left,he.tsum_add ht] at hh
  change 2*drift r p x ≤ energy r p x + drift r (fold p) (fold x) at hh
  linarith only [mul_le_mul_of_nonneg_left hh hr.1.le,drift_step hr hp hx]

theorem tilt_sum (hr : Discount r) (ha : Box r d a) (hx : UnitPt x) :
    Summable (fun i => a i * orbit x i) := by
  apply Summable.of_norm_bounded ((geometric hr).mul_left d)
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (orbit_unit hx i).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (orbit_unit hx i).2).trans (ha i)

theorem tilt_cost (hr : Discount r) (ha : Box r d a) (hp : UnitPt p) (hx : UnitPt x) :
    tilt a x - tilt a p ≤ d*drift r p x := by
  unfold tilt drift
  rw [← (tilt_sum hr ha hx).tsum_sub (tilt_sum hr ha hp),← tsum_mul_left]
  apply ((tilt_sum hr ha hx).sub (tilt_sum hr ha hp)).tsum_le_tsum _
    ((drift_sum hr hp hx).mul_left d)
  intro i
  rw [← mul_sub,← mul_assoc,abs_sub_comm]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)))

theorem hostile_box (hr : Discount r) (hd : 0 ≤ d) (p x : ℝ) : Box r d (hostile r p x d) := by
  intro i
  have hh := mul_nonneg hd (pow_nonneg hr.1.le i)
  unfold hostile
  split <;> simp [abs_of_nonneg hh]

theorem hostile_cost (hr : Discount r) (hd : 0 ≤ d) (hp : UnitPt p) (hx : UnitPt x) :
    tilt (hostile r p x d) x - tilt (hostile r p x d) p = d*drift r p x := by
  have ha := hostile_box hr hd p x
  unfold tilt drift
  rw [← (tilt_sum hr ha hx).tsum_sub (tilt_sum hr ha hp),← tsum_mul_left]
  apply tsum_congr
  intro i
  unfold hostile
  split
  next h => rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  next h => rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring

theorem box_duality (hr : Discount r) (hd : 0 ≤ d) (hp : UnitPt p) :
    Stable b r p d ↔ ∀ x, UnitPt x → d*drift r p x ≤ defect b p x := by
  constructor
  · intro h x hx
    rw [← hostile_cost hr hd hp hx,defect]
    linarith only [h _ (hostile_box hr hd p x) x hx]
  intro h a ha x hx
  have hh := h x hx
  unfold defect at hh
  linarith only [hh,tilt_cost hr ha hp hx]

end Tent
