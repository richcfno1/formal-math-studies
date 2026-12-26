import Thinning

/-!
# Bounds from the first nonzero layer

When the coefficients grow by at most a factor `S.card / c`, a short
reciprocal displacement makes the term norms decrease geometrically.
The first nonzero coefficient then excludes other nearby roots. On the
positive real ray we also retain a signed estimate for the full sum.
-/

open Finset
noncomputable section
namespace Shearer

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : V → ℝ}
  {S : Finset V} {c : ℝ} {j : ℕ}

def Tail (G : SimpleGraph V) (p : V → ℝ) (S : Finset V) (c : ℝ) (j : ℕ) : Prop :=
  ∀ k : ℕ, j ≤ k → c * mass (Z G p) S (k+1) ≤ S.card * mass (Z G p) S k

theorem layer_bound (hcl : Closed G p S) (hc : 0 < c) (htail : Tail G p S c j)
    {y : ℂ} (hy : 2 * (S.card : ℝ) * ‖y‖ ≤ c) (n : ℕ) :
    ‖∑ k ∈ range n, y ^ (k+j) * (mass (Z G p) S (k+j) : ℂ)‖ ≤
      2 * ‖y‖ ^ j * mass (Z G p) S j := by
  induction n generalizing j with
  | zero =>
      rw [sum_range_zero, norm_zero]
      exact mul_nonneg (by positivity) (mass_nonneg hcl _)
  | succ n ih =>
      have hstep : 2 * ‖y‖ * mass (Z G p) S (j+1) ≤ mass (Z G p) S j := by
        apply le_of_mul_le_mul_left _ hc
        calc
          _ = 2 * ‖y‖ * (c * mass (Z G p) S (j+1)) := by ring
          _ ≤ 2 * ‖y‖ * (S.card * mass (Z G p) S j) :=
            mul_le_mul_of_nonneg_left (htail j le_rfl) (by positivity)
          _ = 2 * S.card * ‖y‖ * mass (Z G p) S j := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hy (mass_nonneg hcl _)
      have hb := ih (j := j+1) (fun k hk => htail k (by omega))
      rw [sum_range_succ']
      apply le_trans (norm_add_le _ _)
      simp only [Nat.zero_add, Nat.add_right_comm _ 1 j, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (mass_nonneg hcl _)]
      simp only [← Nat.add_assoc] at hb
      rw [pow_succ] at hb
      linarith only [hb, mul_le_mul_of_nonneg_left hstep (pow_nonneg (norm_nonneg y) j)]

theorem local_gap (hcl : Closed G p S) (hc : 0 < c) (htail : Tail G p S c 1)
    (h0 : Z G p S = 0) (h1 : 0 < mass (Z G p) S 1) (hs : 0 < S.card)
    {t : ℂ} (ht : t ≠ 0) (hne : t ≠ 1) (hz : Z G (ray p t) S = 0) :
    c ≤ 2 * (S.card : ℝ) * ‖1/t - 1‖ := by
  let y := 1/t - 1
  have hy : y ≠ 0 := sub_ne_zero.mpr (mt (div_eq_one_iff_eq ht).mp (Ne.symm hne))
  change c ≤ 2 * (S.card : ℝ) * ‖y‖
  by_contra! hsmall
  rw [thinning G p S t ht] at hz
  have hsum := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ ht)
  change ∑ k ∈ range (S.card+1), y^k * (mass (Z G p) S k : ℂ) = 0 at hsum
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [sum_range_succ', mass_zero, h0, Complex.ofReal_zero, mul_zero, add_zero,
    hn, sum_range_succ'] at hsum
  have hb := layer_bound hcl hc (j := 2) (fun k hk => htail k (by omega)) hsmall.le n
  simp only [Nat.zero_add, Nat.add_assoc, Nat.reduceAdd, pow_one] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h1] at hb
  have hlt := mul_lt_mul_of_pos_right hsmall (mul_pos (norm_pos_iff.mpr hy) h1)
  have hle := mul_le_mul_of_nonneg_left (htail 1 le_rfl) (show 0 ≤ 2 * ‖y‖ ^ 2 by positivity)
  linarith only [hlt, hle, mul_le_mul_of_nonneg_left hb hc.le]

theorem radial_remainder (hcl : Closed G p S) (hc : 0 < c) (htail : Tail G p S c 1)
    {r : ℝ} (hr : 1 ≤ r) (hsmall : 4 * (S.card : ℝ) * (r-1) ≤ c) :
    r ^ S.card * (Z G p S - 2 * (r-1) * mass (Z G p) S 1) ≤
      Z G (fun i => r * p i) S := by
  have hr0 : 0 < r := by linarith
  let y : ℂ := 1 / (r : ℂ) - 1
  have hy : ‖y‖ ≤ r - 1 := by
    have h : y = ((1 / r - 1 : ℝ) : ℂ) := by
      simp only [y, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
    rw [h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (div_le_self zero_le_one hr))]
    rw [show -(1 / r - 1) = (r - 1) / r by field_simp; ring]
    exact div_le_self (sub_nonneg.mpr hr) hr
  have hsmall' : 2 * (S.card : ℝ) * ‖y‖ ≤ c := by
    have hsn : 0 ≤ (S.card : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hy hsn, mul_nonneg hsn (norm_nonneg y)]
  let R := ∑ k ∈ range S.card, y^(k+1) * (mass (Z G p) S (k+1) : ℂ)
  have heq : Z G (fun i => r * p i) S = r ^ S.card * (R.re + Z G p S) := by
    have h : (↑(Z G (fun i => r * p i) S : ℝ) : ℂ) = Z G (ray p (r : ℂ)) S := by
      simp only [Z, ray, Complex.ofReal_sum, apply_ite Complex.ofReal,
        Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_zero]
    rw [thinning G p S r (Complex.ofReal_ne_zero.mpr hr0.ne'), sum_range_succ', mass_zero,
      pow_zero, one_mul, ← Complex.ofReal_pow] at h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.add_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h'
    exact h'
  have hb : ‖R‖ ≤ 2 * (r-1) * mass (Z G p) S 1 := by
    refine le_trans (layer_bound hcl hc htail hsmall' S.card) ?_
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by norm_num)) (mass_nonneg hcl _)
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0.le S.card)
  have h := Complex.re_le_norm (-R)
  rw [Complex.neg_re, norm_neg] at h
  linarith

theorem radial_full (hcl : Closed G p S) (hc : 0 < c) (htail : Tail G p S c 1)
    (h0 : Z G p S = 0) {r : ℝ} (hr : 1 ≤ r) (hsmall : 4 * (S.card : ℝ) * (r-1) ≤ c) :
    -(2 * r ^ S.card * (r-1) * mass (Z G p) S 1) ≤ Z G (fun i => r * p i) S := by
  have hb := radial_remainder hcl hc htail hr hsmall
  rw [h0] at hb
  linarith only [hb]

theorem radial_sub (hcl : Closed G p S) (hc : 0 < c) (htail : Tail G p S c 0)
    {r : ℝ} (hr : 1 ≤ r) (hsmall : 4 * (S.card : ℝ) * (r-1) ≤ c) :
    r ^ S.card * Z G p S / 2 ≤ Z G (fun i => r * p i) S := by
  refine le_trans ?_ (radial_remainder hcl hc (fun k _ => htail k (Nat.zero_le k)) hr hsmall)
  have h := htail 0 le_rfl
  rw [mass_zero] at h
  have hlow : Z G p S / 2 ≤ Z G p S - 2 * (r-1) * mass (Z G p) S 1 := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr),
      mul_le_mul_of_nonneg_right hsmall (hcl S (Subset.refl _))]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hlow (pow_nonneg (zero_le_one.trans hr) _)

end Shearer
