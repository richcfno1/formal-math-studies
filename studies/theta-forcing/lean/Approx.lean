import Spine

/-! L² bounds for replacing all the off-path branches by their mean-field weights. -/

namespace Theta

variable {V : Type} [Fintype V]

theorem avg_pair {U : Type} [Fintype U] (f : V → U → ℝ) :
    (avg fun z : V × U => f z.1 z.2) = avg fun x => avg fun y => f x y := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_eq_mul_inv, ← Finset.sum_mul, mul_inv]
  ring

theorem energy_mono {f g : V → ℝ} (h : ∀ x, f x ^ 2 ≤ g x ^ 2) :
    energy f ≤ energy g := avg_mono h

theorem energy_mul (a : ℝ) (f : V → ℝ) :
    energy (fun x => a * f x) = a ^ 2 * energy f := by
  simp only [energy, mul_pow, avg_mul]

theorem energy_add {f g : V → ℝ} {a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hf : energy f ≤ a ^ 2 * v) (hg : energy g ≤ b ^ 2 * v) :
    energy (fun x => f x + g x) ≤ (a + b)^2 * v := by
  have hc : (avg fun x => f x * g x) ^ 2 ≤ (a * b * v) ^ 2 := by
    refine (avg_cs f g).trans ?_
    rw [show (a * b * v) ^ 2 = (a ^ 2 * v) * (b ^ 2 * v) by ring]
    exact mul_le_mul hf hg (energy_nonneg _) (by positivity)
  have hx := le_of_sq_le_sq hc (by positivity)
  unfold energy at *
  simp only [add_sq, mul_assoc, avg_add, avg_mul]
  linarith

theorem product_error (f g u v : V → ℝ) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hf : energy (fun x => f x - u x) ≤ a^2 * d)
    (hg : energy (fun x => g x - v x) ≤ b^2 * d)
    (hu : ∀ x, u x ^ 2 ≤ 1) (hg1 : ∀ x, g x ^ 2 ≤ 1) :
    energy (fun x => f x * g x - u x * v x) ≤ (a + b)^2 * d := by
  have h₁ : energy (fun x => (f x - u x) * g x) ≤ a^2 * d := by
    refine le_trans (energy_mono ?_) hf
    intro x
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (hg1 x)
  have h₂ : energy (fun x => u x * (g x - v x)) ≤ b^2 * d := by
    refine le_trans (energy_mono ?_) hg
    intro x
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (hu x)
  convert energy_add ha hb hd h₁ h₂ using 2
  funext x
  ring

variable [Nonempty V]

theorem step_sq (W : Host V) (f : V → ℝ) (x : V) : step W f x ^ 2 ≤ energy f := by
  have h : energy (W.w x) ≤ 1 :=
    (avg_mono fun y => pow_le_one₀ (W.lo x y) (W.hi x y)).trans_eq (avg_const V 1)
  exact (avg_cs (W.w x) f).trans (mul_le_of_le_one_left (energy_nonneg _) h)

theorem contraction (W : Host V) (f : V → ℝ) : energy (step W f) ≤ energy f :=
  (avg_mono (step_sq W f)).trans_eq (avg_const V _)

theorem branch_error (W : Host V) (t : Tree) :
    energy (fun x => root W t x - p W ^ edges t) ≤ (edges t : ℝ)^2 * variance W := by
  have hd : 0 ≤ variance W := energy_nonneg _
  have hu (k : ℕ) : (p W ^ k)^2 ≤ 1 := pow_le_one₀ (pow_nonneg (p_lo W) _)
    (pow_le_one₀ (p_lo W) (p_hi W))
  induction t with
  | point => simp [edges, root, energy, avg_const]
  | edge t ih =>
    let f := fun x => root W t x - p W ^ edges t
    have h₁ := (contraction W f).trans ih
    have h₂ : energy (fun x => p W ^ edges t * (deg W x - p W)) ≤ 1^2 * variance W := by
      rw [energy_mul, one_pow, one_mul]
      exact mul_le_of_le_one_left hd (hu _)
    rw [edges, Nat.cast_add, Nat.cast_one]
    convert energy_add (by positivity) zero_le_one hd h₁ h₂ using 2
    funext x
    simp only [root, step, f, mul_sub, avg_sub, avg_mul_right, pow_succ, deg]
    ring
  | fork t u ih jh =>
    rw [edges, Nat.cast_add, pow_add]
    exact product_error _ _ (fun _ => p W ^ edges t) (fun _ => p W ^ edges u)
      (by positivity) (by positivity) hd ih jh (fun _ => hu _)
      (fun x => pow_le_one₀ (root_lo W u x) (root_hi W u x))

end Theta
