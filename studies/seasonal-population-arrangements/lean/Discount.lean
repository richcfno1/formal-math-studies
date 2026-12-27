import Pulse

/-!
# Quantitative convexity of integer powers

Subtract one quadratic correction and use the successive slopes of
the remainder. The same estimate controls a mixture of schedules and
integer balancing of each possible window.
-/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

def curve (r : ℝ) (n : ℕ) : ℝ := (1-r)^2 * r^n / 2

def corrected (r : ℝ) (n k : ℕ) : ℝ := r^k - curve r n*(k:ℝ)^2

def slope (r : ℝ) (k : ℕ) : ℝ := r^(k+1)-r^k

theorem curve_pos (hr : Rate r) (n : ℕ) : 0 < curve r n :=
  div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hr.2)) (pow_pos hr.1 _)) (by norm_num)

theorem next_slope (hr : Rate r) (hk : k ≤ n) :
    corrected r n (k+1) - corrected r n k ≤
      corrected r n (k+1+1) - corrected r n (k+1) := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.1.le hr.2.le hk)
    (sq_nonneg (1-r))
  unfold corrected curve
  simp only [pow_succ,Nat.cast_add,Nat.cast_one]
  linarith

theorem slopes (hr : Rate r) (hab : a ≤ b) (hb : b ≤ n) :
    corrected r n (a+1) - corrected r n a ≤
      corrected r n (b+1) - corrected r n b := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih =>
    have h' : b ≤ n := by omega
    exact (ih h').trans (next_slope hr h')

theorem tangent (hr : Rate r) (ha : a ≤ n) (hb : b ≤ n) :
    corrected r n a + (corrected r n (a+1)-corrected r n a)*(b-a) ≤
      corrected r n b := by
  rcases le_total a b with h|h
  · induction b,h using Nat.le_induction with
    | base => simp
    | succ b h ih =>
      have h' : b ≤ n := by omega
      rw [Nat.cast_add,Nat.cast_one]
      linarith [ih h',slopes hr h h']
  · have hl (j : ℕ) (h₁ : b ≤ j) (h₂ : j ≤ a) :
        corrected r n j - corrected r n b ≤
          (corrected r n (a+1)-corrected r n a)*(j-b) := by
      induction j,h₁ using Nat.le_induction with
      | base => simp
      | succ j h ih =>
        have h' : j ≤ a := by omega
        rw [Nat.cast_add,Nat.cast_one]
        linarith [ih h',slopes hr h' ha]
    linarith [hl a h le_rfl]

def excess (b a : ℕ) : ℝ := ((b:ℝ)-a)*(b-a-1)

theorem excess_nonneg (b a : ℕ) : 0 ≤ excess b a := by
  unfold excess
  rcases le_or_gt b a with h|h
  · have ht : (b:ℝ)≤a := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have ht : (a:ℝ)+1≤b := by exact_mod_cast Nat.succ_le_iff.mpr h
    exact mul_nonneg (by linarith) (by linarith)

theorem excess_zero (b a : ℕ) : excess b a = 0 ↔ b=a ∨ b=a+1 := by
  unfold excess
  rw [mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_iff_eq_add,add_comm (1:ℝ)]
  exact_mod_cast Iff.rfl

theorem power_support (hr : Rate r) (ha : a ≤ n) (hb : b ≤ n) :
    r^a + slope r a*((b:ℝ)-a) + curve r n * excess b a ≤ r^b := by
  have h := tangent hr ha hb
  unfold corrected at h
  rw [Nat.cast_add,Nat.cast_one] at h
  unfold excess slope
  linarith

theorem mix_support (hr : Rate r) (ha : a ≤ n)
    {c : ZMod m → ℝ} (hc : ShiftMean c)
    {f : ZMod m → ℕ} (hf : ∀ j, f j ≤ n)
    (he : (a:ℝ) = ∑ j, c j * f j) :
    r^a + curve r n * ((∑ j, c j*(f j:ℝ)^2)-(a:ℝ)^2) ≤
      ∑ j, c j*r^(f j) := by
  have hd := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (power_support hr ha (hf j)) (hc.1 j)
  let z := slope r a-curve r n*(2*a+1)
  have hid (j : ZMod m) :
      c j * (r^a + slope r a*((f j:ℝ)-a) + curve r n * excess (f j) a) =
      c j*(r^a-z*a-curve r n*(a:ℝ)^2) + z*(c j*f j) + curve r n*(c j*(f j:ℝ)^2) := by
    unfold z excess
    ring
  simp_rw [hid] at hd
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,hc.2,← he] at hd
  linarith

theorem mix_bound (hr : Rate r) (ha : a ≤ n)
    {c : ZMod m → ℝ} (hc : ShiftMean c) {f : ZMod m → ℕ}
    (hf : ∀ j, f j ≤ n) (he : (a:ℝ) = ∑ j, c j * f j) :
    r^a ≤ ∑ j, c j*r^(f j) := by
  have hv : 0 ≤ ∑ j, c j * (f j:ℝ)^2 - (a:ℝ)^2 := by
    have h' (j) : 0 ≤ c j * (f j:ℝ)^2 - (2*a:ℝ)*(c j*f j) + c j*(a:ℝ)^2 := by
      linarith [mul_nonneg (hc.1 j) (sq_nonneg ((f j:ℝ)-a))]
    have h := sum_nonneg (s := univ) (fun j _ => h' j)
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,← he,hc.2] at h
    linarith
  exact (le_add_of_nonneg_right (mul_nonneg (curve_pos hr n).le hv)).trans
    (mix_support hr ha hc hf he)

end
end Season
