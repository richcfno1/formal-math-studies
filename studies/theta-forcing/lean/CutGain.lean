import WalkLaws

/-! Reversibility and recovery of the normalized cut from two walk tests. -/

namespace Theta

variable {V : Type} [Fintype V]

theorem normSq_nonneg (W : Host V) (f : V → ℝ) : 0 ≤ normSq W f :=
  avg_nonneg fun x => mul_nonneg (deg_lo W x) (sq_nonneg _)

theorem normSq_bound (W : Host V) (f : V → ℝ) (hf : ∀ x, f x ^ 2 ≤ 1) :
    normSq W f ≤ p W := by
  simpa only [normSq, stat_const, mul_one] using stat_mono W (g := fun _ => 1) hf

theorem stat_cs (W : Host V) (f g : V → ℝ) :
    (stat W fun x => f x * g x) ^ 2 ≤ normSq W f * normSq W g := by
  have ht (x : V) :
      Real.sqrt (deg W x) * f x * (Real.sqrt (deg W x) * g x) =
      deg W x * (f x * g x) := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (deg_lo W x)]
  simpa only [normSq, stat, ht, energy, mul_pow, Real.sq_sqrt (deg_lo W _)] using
    avg_cs (fun x => Real.sqrt (deg W x) * f x) (fun x => Real.sqrt (deg W x) * g x)

theorem trans_adjoint (W : Host V) (f g : V → ℝ) :
    (stat W fun x => trans W f x * g x) = stat W fun x => f x * trans W g x := by
  simp only [stat, ← mul_assoc, deg_trans, mul_comm (deg W _) (f _),
    mul_assoc (f _), adjoint]

theorem chain_logconvex (W : Host V) (f : V → ℝ) (n : ℕ) :
    normSq W (chain W (n + 1) f) ^ 2 ≤ normSq W (chain W n f) * normSq W (chain W (n + 2) f) := by
  have h := stat_cs W (chain W n f) (trans W (chain W (n + 1) f))
  rw [← trans_adjoint] at h
  simpa only [normSq, pow_two, chain] using h

/-- The stationary weights total p. Normalization keeps each power dimensionless. -/
theorem chain_gain (W : Host V) (n : ℕ) (hn : 1 ≤ n) (hp : 0 < p W)
    (g : V → ℝ) (hg : ∀ x, g x ^ 2 ≤ 1) :
    (normSq W (trans W g) / p W) ^ n ≤ normSq W (chain W n g) / p W := by
  have hc (m : ℕ) :
      (normSq W (chain W (m + 1) g) / p W) ^ 2 ≤
        normSq W (chain W m g) / p W * (normSq W (chain W (m + 2) g) / p W) := by
    rw [div_pow, div_mul_div_comm, sq (p W)]
    exact div_le_div_of_nonneg_right (chain_logconvex W g m) (by positivity)
  exact logconvex_gain (fun m => normSq W (chain W m g) / p W)
    (fun _ => div_nonneg (normSq_nonneg W _) hp.le)
    ((div_le_one hp).mpr (normSq_bound W g hg)) hc n hn

theorem stat_test (W : Host V) (n : ℕ) (hn : 1 ≤ n) (hp : 0 < p W)
    (f g : V → ℝ) (hf : ∀ x, f x ^ 2 ≤ 1) (hg : ∀ x, g x ^ 2 ≤ 1) :
    ((stat W fun x => f x * trans W g x) / p W) ^ (2 * n) ≤
      normSq W (chain W n g) / p W := by
  rw [pow_mul]
  refine le_trans (pow_le_pow_left₀ (sq_nonneg _) ?_ n) (chain_gain W n hn hp g hg)
  have h := div_le_div_of_nonneg_right (stat_cs W f (trans W g)) (sq_nonneg (p W))
  rw [div_pow]
  refine h.trans ?_
  rw [sq, mul_div_mul_comm]
  exact mul_le_of_le_one_left (div_nonneg (normSq_nonneg W _) hp.le)
    ((div_le_one hp).mpr (normSq_bound W f hf))

theorem even_add_bound (a b : ℝ) (n : ℕ) :
    (a + b) ^ (2 * n) ≤ 4 ^ n * (a ^ (2 * n) + b ^ (2 * n)) := by
  simp only [pow_mul]
  calc
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ n :=
      pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg (a - b)]) _
    _ ≤ 2 ^ n * (2 ^ n * ((a ^ 2) ^ n + (b ^ 2) ^ n)) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (add_pow_le (sq_nonneg a) (sq_nonneg b) n).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1))
          (by positivity))
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

theorem cut_stat (W : Host V) (s t : V → ℝ) :
    cut W s t =
      (stat W fun x => s x * trans W (fun y => t y - avg t) x) +
      (stat W fun x => avg t * trans W (fun y => s y - avg s) x) := by
  rw [stat_mul W (avg t), stat_trans, stat_sub, stat_const, trans_sub, trans_const]
  have h : (stat W fun x => s x * trans W t x) = avg fun x => s x * step W t x := by
    simp only [stat, mul_left_comm (deg W _) (s _), deg_trans]
  simp only [cut, mul_sub, stat_sub, h, avg_sub, avg_mul_right]
  unfold stat
  simp only [← mul_assoc, avg_mul_right]
  ring

variable [Nonempty V]

theorem avg_interval (t : V → ℝ) (ht : ∀ x, 0 ≤ t x ∧ t x ≤ 1) :
    0 ≤ avg t ∧ avg t ≤ 1 :=
  ⟨avg_nonneg fun x => (ht x).1, (avg_mono fun x => (ht x).2).trans_eq (avg_const V 1)⟩

theorem center_interval (t : V → ℝ) (ht : ∀ x, 0 ≤ t x ∧ t x ≤ 1) (x : V) :
    (t x - avg t) ^ 2 ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := avg_interval t ht
  obtain ⟨h₃, h₄⟩ := ht x
  rw [sq_le_one_iff_abs_le_one, abs_le]
  constructor <;> linarith

/-- One test detects the stationary mean shift, the other detects mixing.
Both are centered with respect to uniform vertex measure. -/
theorem cut_gain (W : Host V) (n : ℕ) (hn : 1 ≤ n) (hp : 0 < p W) (s t : V → ℝ)
    (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1) (ht : ∀ x, 0 ≤ t x ∧ t x ≤ 1) :
    (cut W s t / p W) ^ (2 * n) ≤ 4 ^ n *
      (normSq W (chain W n (fun x => t x - avg t)) / p W +
       normSq W (chain W n (fun x => s x - avg s)) / p W) := by
  rw [cut_stat, add_div]
  refine (even_add_bound _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact add_le_add
    (stat_test W n hn hp s _ (fun x => pow_le_one₀ (hs x).1 (hs x).2) (center_interval t ht))
    (stat_test W n hn hp (fun _ => avg t) _
      (fun _ => pow_le_one₀ (avg_interval t ht).1 (avg_interval t ht).2) (center_interval s hs))

end Theta
