import TunnelGraph

/-!
# An adjustable root separation scale for weighted paths

At unit activity each arm has ratio `q`. Above unit activity the
difference from this ratio grows relative to the arm value at a rate
controlled by `(1-q)/q`. After a sign change a different invariant
keeps the arm polynomial nonpositive without dividing by it.
-/

noncomputable section
namespace Shearer

def half (q t : ℝ) : ℕ → ℝ := armPoly (t * (1-q)) (t * (q * (1-q)))

theorem half_step (q t : ℝ) (n : ℕ) :
    half q t (n+2) = half q t (n+1) - t * (q * (1-q)) * half q t n := by
  rw [half, armPoly.eq_3]

theorem half_continuous (q : ℝ) (n : ℕ) : Continuous (fun t => half q t n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const.sub (continuous_id.mul continuous_const)
  | more _ ih ih' => exact ih'.sub ((continuous_id.mul continuous_const).mul ih)

theorem half_one (q : ℝ) (n : ℕ) : half q 1 n = q ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [half, armPoly]
  | one => simp [half, armPoly]
  | more n ih ih' =>
    rw [half_step, ih', ih, pow_succ _ (n+1), pow_succ]
    ring

variable {q t : ℝ} {k : ℕ}

theorem half_below (hq : 0 < q) (hQ : q ≤ 1 / 4) (_ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) :
    0 < half q t n ∧ q * half q t n ≤ half q t (n+1) := by
  have h : 0 < 1-q := by linarith
  induction n with
  | zero =>
    simp only [half, armPoly]
    constructor
    · exact zero_lt_one
    · linarith only [mul_le_mul_of_nonneg_right hu h.le]
  | succ n ih =>
    rw [half_step]
    refine ⟨lt_of_lt_of_le (mul_pos hq ih.1) ih.2, ?_⟩
    have he := mul_le_mul_of_nonneg_left ih.2 h.le
    have hb := mul_le_mul_of_nonneg_right hu (mul_nonneg (mul_pos hq h).le ih.1.le)
    linarith only [he, hb]

theorem half_extend (hq : 0 < q) (hQ : q ≤ 1 / 4) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hk : 0 < k) : 0 < half q t k - t * (q * (1-q)) * half q t (k-1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨hp, hl⟩ := half_below hq hQ ht hu n
  have h : 0 < 1-q := by linarith
  have hb := mul_le_mul_of_nonneg_right hu (mul_pos (mul_pos hq h) hp).le
  rw [Nat.succ_sub_one]
  linarith only [hl, hb, mul_pos (sq_pos_of_pos hq) hp]

theorem half_above (hq : 0 < q) (hQ : q ≤ 1/4) (hl : 1 ≤ t)
    (hu : t * (q * (1-q)) ≤ 1/4) (n : ℕ) :
    (half q t n ≤ 0 ∧ 2 * half q t (n+1) ≤ half q t n) ∨
    (0 < half q t n ∧ half q t n ≤ q^n ∧
      half q t (n+1) - q * half q t n ≤ (1-q)^(n+1) * (1-t)) := by
  have h : 0 < 1-q := by linarith
  have hb : 0 < t * (q * (1-q)) := mul_pos (by linarith) (mul_pos hq h)
  induction n with
  | zero =>
    right
    simp only [half, armPoly, pow_zero, Nat.zero_add, pow_one]
    exact ⟨zero_lt_one, le_rfl, by linarith⟩
  | succ n ih =>
    rw [half_step]
    rcases ih with ⟨hn, ha⟩ | ⟨hn, ha, hd⟩
    · left
      have he := mul_le_mul_of_nonpos_right hu hn
      constructor <;> linarith
    rcases le_or_gt (half q t (n+1)) 0 with he | he
    · exact .inl ⟨he, by linarith only [he, mul_pos hb hn]⟩
    right
    refine ⟨he, ?_, ?_⟩
    · rw [pow_succ]
      have hm := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h.le (n+1)) (sub_nonpos.mpr hl)
      linarith only [hm, hd, mul_le_mul_of_nonneg_left ha hq.le]
    · rw [pow_succ _ (n+1)]
      have hm := mul_le_mul_of_nonneg_right hl (mul_pos (mul_pos hq h) hn).le
      linarith only [hm, mul_le_mul_of_nonneg_left hd h.le]

/-- Below the unit parameter, the two characteristic roots give complementary bounds. -/
theorem half_sandwich (hq : 0 < q) (hQ : q ≤ 1/4) (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) :
    (1-q)^(n+1) * (1-t) ≤ half q t (n+1) - q * half q t n ∧
    (1-q) * half q t n - half q t (n+1) ≤ (1-2*q) * q^n := by
  have h : 0 < 1-q := by linarith
  induction n with
  | zero =>
    simp only [half, armPoly, pow_zero, Nat.zero_add, pow_one]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right hu h.le]
  | succ n ih =>
    have hp := (half_below hq hQ ht hu n).1
    have hm := mul_le_mul_of_nonneg_right hu (mul_pos (mul_pos hq h) hp).le
    rw [half_step, pow_succ (1-q) (n+1), pow_succ q]
    constructor
    · linarith only [hm, mul_le_mul_of_nonneg_left ih.1 h.le]
    · linarith only [hm, mul_le_mul_of_nonneg_left ih.2 hq.le]

theorem half_scale (hq : 0 < q) (hQ : q ≤ 1/4) (n : ℕ) :
    (1-q)^(n+1) * (2 * (q / (1-q))^n) = 2 * (1-q) * q^n := by
  have h : 0 < 1-q := by linarith
  rw [pow_succ, div_pow]
  field_simp

theorem half_left (hq : 0 < q) (hQ : q ≤ 1/4) (ht : 0 ≤ t)
    (hu : t ≤ 1 - 2 * (q / (1-q))^(k-1)) (hk : 0 < k) :
    0 < half q t (k-1) ∧ half q t (k-1) ≤ 2 * half q t k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one] at hu ⊢
  have h : 0 < 1-q := by linarith
  have hx := pow_pos (div_pos hq h) n
  have hl : t ≤ 1 := by linarith
  refine ⟨(half_below hq hQ ht hl n).1, ?_⟩
  obtain ⟨ha, hb⟩ := half_sandwich hq hQ ht hl n
  have hs := mul_le_mul_of_nonneg_left
    (show 2 * (q / (1-q))^n ≤ 1-t by linarith) (pow_nonneg h.le (n+1))
  rw [half_scale hq hQ] at hs
  linarith only [ha, hb, hs, pow_pos hq n]

theorem half_right (hq : 0 < q) (hQ : q ≤ 1/4)
    (ht : 1 + 2 * (q / (1-q))^(k-1) ≤ t) (hu : t * (q * (1-q)) ≤ 1/4) (hk : 0 < k) :
    2 * half q t k ≤ -|half q t (k-1)| := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one] at ht ⊢
  have h : 0 < 1-q := by linarith
  have hx := pow_pos (div_pos hq h) n
  have hl : 1 ≤ t := by linarith
  rcases half_above hq hQ hl hu n with ⟨hn, ha⟩ | ⟨hn, ha, hd⟩
  · rw [abs_of_nonpos hn, neg_neg]
    exact ha
  rw [abs_of_pos hn]
  have hs := mul_le_mul_of_nonneg_left
    (show 2 * (q / (1-q))^n ≤ t-1 by linarith) (pow_nonneg h.le (n+1))
  rw [half_scale hq hQ] at hs
  linarith only [hd, hs, ha, mul_le_mul_of_nonneg_left ha hq.le,
    mul_le_mul_of_nonneg_right hQ (pow_nonneg hq.le n), pow_pos hq n]

end Shearer
