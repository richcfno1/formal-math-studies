import Dynamics

/-!
The objective is a series of ordinary weighted tent iterates.
The coefficients include the preceding slack weight.
-/

noncomputable section
namespace Tent

abbrev Weights := ℕ → ℝ

def Discount (r : ℝ) : Prop := 0 < r ∧ r < 1

def Envelope (b : Weights) (r l u : ℝ) : Prop :=
  Discount r ∧ 0 < l ∧ 0 < u ∧ ∀ i, l*r^i ≤ b i ∧ b i ≤ u*r^i

def slope (b : Weights) (p : ℝ) (i : ℕ) : ℝ := 2*side (orbit p i)*b i

def lag (b : Weights) : Weights
  | 0 => 0
  | i+1 => b i

def coeff (b : Weights) (p : ℝ) (i : ℕ) : ℝ := slope b p i + lag b i

def score (b : Weights) (p x : ℝ) : ℝ := ∑' i, coeff b p i * orbit x i

def defect (b : Weights) (p x : ℝ) : ℝ := score b p p - score b p x

def energy (r p x : ℝ) : ℝ := ∑' i, r^i * loss (orbit p i) (orbit x i)

variable {p x r l u : ℝ} {b : Weights}

theorem weight_pos (hb : Envelope b r l u) (i : ℕ) : 0 < b i :=
  (mul_pos hb.2.1 (pow_pos hb.1.1 i)).trans_le (hb.2.2.2 i).1

theorem geometric (hr : Discount r) : Summable (fun n : ℕ => r^n) :=
  summable_geometric_of_lt_one hr.1.le hr.2

theorem energy_sum (hr : Discount r) (p : ℝ) (hx : UnitPt x) :
    Summable (fun n => r^n * loss (orbit p n) (orbit x n)) := by
  apply Summable.of_nonneg_of_le _ _ ((geometric hr).mul_right 2)
  · exact fun n => mul_nonneg (pow_nonneg hr.1.le _) (loss_range _ (orbit_unit hx n)).1
  exact fun i => mul_le_mul_of_nonneg_left (loss_range _ (orbit_unit hx i)).2 (pow_nonneg hr.1.le _)

theorem energy_bounds (hr : Discount r) (p : ℝ) (hx : UnitPt x) :
    0 ≤ energy r p x ∧ energy r p x ≤ 2/(1-r) := by
  refine ⟨tsum_nonneg (fun n =>
    mul_nonneg (pow_nonneg hr.1.le _) (loss_range _ (orbit_unit hx n)).1),?_⟩
  have hh := (energy_sum hr p hx).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (loss_range _ (orbit_unit hx i)).2 (pow_nonneg hr.1.le _))
    ((geometric hr).mul_right 2)
  rw [tsum_mul_right,tsum_geometric_of_lt_one hr.1.le hr.2,mul_comm,← div_eq_mul_inv] at hh
  exact hh

theorem energy_step (hr : Discount r) (p : ℝ) (hx : UnitPt x) :
    energy r p x = loss p x + r*energy r (fold p) (fold x) := by
  unfold energy
  rw [(energy_sum hr p hx).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [orbit, pow_zero,one_mul]
  congr 1
  apply tsum_congr
  intro i
  rw [pow_succ]
  change _ * loss (orbit p (i+1)) (orbit x (i+1)) = _
  rw [advance,advance]
  ring

theorem slope_sum (hb : Envelope b r l u) (p : ℝ) (hx : UnitPt x) :
    Summable (fun n => slope b p n * orbit x n) := by
  apply Summable.of_norm_bounded ((geometric hb.1).mul_left (2*u))
  intro i
  rw [Real.norm_eq_abs,abs_mul,slope,abs_mul,abs_mul,abs_of_pos (weight_pos hb i),
    abs_of_nonneg (orbit_unit hx i).1,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht : |side (orbit p i)| = 1 := by unfold side; split <;> norm_num
  rw [ht,mul_one]
  have h₁ := mul_le_of_le_one_right (weight_pos hb i).le (orbit_unit hx i).2
  linarith only [h₁,(hb.2.2.2 i).2]

theorem shifted_sum (hb : Envelope b r l u) (hx : UnitPt x) :
    Summable (fun n => b n * orbit x (n+1)) := by
  apply Summable.of_nonneg_of_le _ _ ((geometric hb.1).mul_left u)
  · exact fun n => mul_nonneg (weight_pos hb n).le (orbit_unit hx _).1
  exact fun i => (mul_le_of_le_one_right (weight_pos hb i).le
    (orbit_unit hx _).2).trans (hb.2.2.2 i).2

theorem score_split (hb : Envelope b r l u) (p : ℝ) (hx : UnitPt x) :
    Summable (fun n => coeff b p n * orbit x n) ∧
    score b p x = ∑' i, (slope b p i * orbit x i + b i * orbit x (i+1)) := by
  have hl : Summable (fun n => lag b n * orbit x n) :=
    (summable_nat_add_iff 1).mp (shifted_sum hb hx)
  have hm := slope_sum hb p hx
  simp only [score,coeff,add_mul]
  refine ⟨hm.add hl,?_⟩
  rw [hm.tsum_add hl,hm.tsum_add (shifted_sum hb hx),hl.tsum_eq_zero_add]
  simp [lag]

theorem calibration (hb : Envelope b r l u) (hp : UnitPt p) (hx : UnitPt x) :
    Summable (fun i => b i * loss (orbit p i) (orbit x i)) ∧
    defect b p x = ∑' i, b i * loss (orbit p i) (orbit x i) := by
  have h₁ := (slope_sum hb p hp).add (shifted_sum hb hp)
  have h₂ := (slope_sum hb p hx).add (shifted_sum hb hx)
  have he (i : ℕ) : b i * loss (orbit p i) (orbit x i) =
      (slope b p i * orbit p i + b i * orbit p (i+1)) -
      (slope b p i * orbit x i + b i * orbit x (i+1)) := by
    simp only [loss,slope,orbit]
    ring
  simp only [he,defect,(score_split hb p hp).2,(score_split hb p hx).2]
  exact ⟨h₁.sub h₂,(h₁.tsum_sub h₂).symm⟩

theorem comparison (hb : Envelope b r l u) (hp : UnitPt p) (hx : UnitPt x) :
    l * energy r p x ≤ defect b p x ∧ defect b p x ≤ u * energy r p x := by
  obtain ⟨hs,he⟩ := calibration hb hp hx
  have hh := energy_sum hb.1 p hx
  rw [he,energy,← tsum_mul_left,← tsum_mul_left]
  constructor
  · apply (hh.mul_left l).tsum_le_tsum _ hs
    intro i
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb.2.2.2 i).1 (loss_range _ (orbit_unit hx i)).1
  apply hs.tsum_le_tsum _ (hh.mul_left u)
  intro i
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb.2.2.2 i).2 (loss_range _ (orbit_unit hx i)).1

end Tent
