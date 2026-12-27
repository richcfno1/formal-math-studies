import Base

/-! Self-adjoint walk energies and centering on irregular hosts. -/

namespace Theta

/-- The energy ratios cannot fall below the first energy when the initial
energy is at most one. Cancellation is used only at strictly positive terms. -/
theorem ratio_gain (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (h₀ : a 0 ≤ 1)
    (hc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) (n : ℕ) :
    a n * a 1 ≤ a (n + 1) := by
  induction n with
  | zero => simpa using mul_le_mul_of_nonneg_right h₀ (ha 1)
  | succ n ih =>
    rcases (ha (n + 1)).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact ha _
    apply le_of_mul_le_mul_left _ h
    calc
      a (n + 1) * (a (n + 1) * a 1) = a (n + 1) ^ 2 * a 1 := by ring
      _ ≤ a n * a (n + 2) * a 1 := mul_le_mul_of_nonneg_right (hc n) (ha 1)
      _ = a n * a 1 * a (n + 2) := by ring
      _ ≤ a (n + 1) * a (n + 2) := mul_le_mul_of_nonneg_right ih (ha _)

theorem logconvex_gain (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (h₀ : a 0 ≤ 1)
    (hc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) (n : ℕ) (hn : 1 ≤ n) :
    a 1 ^ n ≤ a n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (ha 1)).trans (ratio_gain a ha h₀ hc n)

variable {V : Type} [Fintype V]

theorem walk_logconvex (W : Host V) (f : V → ℝ) (n : ℕ) :
    energy (walk W (n + 1) f) ^ 2 ≤ energy (walk W n f) * energy (walk W (n + 2) f) := by
  have h := avg_cs (walk W n f) (step W (walk W (n + 1) f))
  rw [← adjoint] at h
  simpa only [energy, pow_two, walk] using h

/-- A one-step obstruction has quantitative consequences at every positive length. -/
theorem power_gain (W : Host V) (n : ℕ) (f : V → ℝ) (hf : energy f ≤ 1) (hn : 1 ≤ n) :
    energy (step W f) ^ n ≤ energy (walk W n f) :=
  logconvex_gain (fun k => energy (walk W k f)) (fun _ => energy_nonneg _) hf
    (walk_logconvex W f) n hn

theorem step_center (W : Host V) (f : V → ℝ) (x : V) :
    step W (fun y => f y - avg f) x = step W f x - deg W x * avg f := by
  simp only [step, mul_sub, avg_sub, avg_mul_right, deg]

variable [Nonempty V]

theorem center_energy_eq (f : V → ℝ) :
    energy (fun x => f x - avg f) = energy f - avg f ^ 2 := by
  unfold energy
  simp only [sub_sq, mul_assoc, avg_add, avg_sub, avg_mul, avg_mul_right, avg_const]
  ring

theorem center_energy (f : V → ℝ) : energy (fun x => f x - avg f) ≤ energy f := by
  rw [center_energy_eq]
  exact sub_le_self _ (sq_nonneg _)

theorem variance_le_one (W : Host V) : variance W ≤ 1 := by
  refine (center_energy (deg W)).trans ?_
  calc
    energy (deg W) ≤ avg (fun _ : V => 1) :=
      avg_mono fun x => pow_le_one₀ (deg_lo W x) (deg_hi W x)
    _ = 1 := avg_const V 1

theorem regular_gain (W : Host V) (n : ℕ) (f : V → ℝ) (hf : energy f ≤ 1) (hn : 1 ≤ n)
    (hr : ∀ x, deg W x = p W) :
    energy (fun x => step W f x - p W * avg f) ^ n ≤
      energy (walk W n (fun x => f x - avg f)) := by
  simpa only [funext (step_center W f), hr] using
    power_gain W n _ ((center_energy f).trans hf) hn

/-- The constant part of the input incurs a degree-variance cost. -/
theorem center_cost (W : Host V) (f : V → ℝ) (hf : energy f ≤ 1) :
    energy (fun x => step W f x - p W * avg f) ≤
      2 * (energy (step W (fun x => f x - avg f)) + variance W) := by
  have hm := (avg_sq f).trans hf
  calc
    _ ≤ avg (fun x => 2 * ((step W (fun y => f y - avg f) x) ^ 2 +
          (deg W x - p W) ^ 2)) := by
      apply avg_mono
      intro x
      rw [step_center]
      have hd := mul_le_mul_of_nonneg_left hm (sq_nonneg (deg W x - p W))
      nlinarith only [hd, sq_nonneg
        ((step W f x - deg W x * avg f) - (deg W x - p W) * avg f)]
    _ = _ := by rw [avg_mul, avg_add]; rfl

theorem center_gain (W : Host V) (n : ℕ) (f : V → ℝ) (hf : energy f ≤ 1) (hn : 1 ≤ n) :
    energy (fun x => step W f x - p W * avg f) ^ n ≤
      4 ^ n * (energy (walk W n (fun x => f x - avg f)) + variance W) := by
  let g := fun x => f x - avg f
  have hv : 0 ≤ variance W := energy_nonneg _
  have h := add_pow_le (energy_nonneg (step W g)) hv n
  calc
    _ ≤ (2 * (energy (step W g) + variance W)) ^ n :=
      pow_le_pow_left₀ (energy_nonneg _) (center_cost W f hf) _
    _ ≤ 2 ^ n * (2 ^ n * (energy (walk W n g) + variance W)) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1))
        (add_le_add (power_gain W n g ((center_energy f).trans hf) hn)
          (pow_le_of_le_one hv (variance_le_one W) (by omega)))
        (add_nonneg (pow_nonneg (energy_nonneg _) _) (pow_nonneg hv _)) (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num [g]

end Theta
