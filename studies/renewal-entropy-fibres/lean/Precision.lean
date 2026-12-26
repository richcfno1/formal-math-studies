import Separation

/-!
# Quantitative prefix recovery

Shifting the origin of the two moments introduces a triangular shear.
This vanishes on a fixed-mean fibre.
-/

noncomputable section
namespace Renewal

def Agree (a b : Mask) (n : ℕ) : Prop := ∀ i < n, a i = b i

def FirstDiff (a b : Mask) (n : ℕ) : Prop := Agree a b n ∧ a n ≠ b n

variable {q : ℝ} {a b : Mask} {n : ℕ}

theorem transport (h : Plastic q) (ha : Normal q a) (hb : Normal q b)
    (hp : Agree a b n) :
    delta q (rest a n) (rest b n) 0 = 0 ∧
    q^n * delta q (rest a n) (rest b n) 1 = delta q a b 1 ∧
    q^n * delta q (rest a n) (rest b n) 2 = delta q a b 2 - 2*n*delta q a b 1 := by
  induction n with
  | zero =>
    rw [rest_zero, rest_zero]
    unfold Normal at *
    simp [delta,ha,hb]
  | succ n ih =>
    obtain ⟨h0,h1,h2⟩ := ih (fun i hi => hp i (Nat.lt_succ_of_lt hi))
    have e : bit (rest a n) 0 = bit (rest b n) 0 := by
      simp [rest, bit, hp n (Nat.lt_succ_self n)]
    unfold delta at *
    have h0' := h0
    rw [moment_zero_step h (rest a n), moment_zero_step h (rest b n)] at h0'
    have e0 : moment q (rest a (n+1)) 0 - moment q (rest b (n+1)) 0 = 0 := by
      rw [rest_add, rest_add, e] at h0'
      apply mul_left_cancel₀ h.1.ne'
      linarith only [h0']
    have hm := h1
    rw [moment_one_step h (rest a n), moment_one_step h (rest b n), rest_add, rest_add] at hm
    have e1 : q^(n+1) * (moment q (rest a (n+1)) 1 - moment q (rest b (n+1)) 1) =
        moment q a 1 - moment q b 1 := by
      rw [pow_succ]
      linarith only [hm, congrArg (fun x => q^n*x) h0]
    refine ⟨e0,e1,?_⟩
    rw [moment_two_step h (rest a n), moment_two_step h (rest b n), rest_add, rest_add] at h2
    rw [pow_succ] at e1 ⊢
    push_cast
    linarith only [h2, e1, congrArg (fun x => q^n*x) h0]

theorem precision (h : Plastic q) (ha : Normal q a) (hb : Normal q b)
    (hp : FirstDiff a b n) :
    q^n / 100000 < |delta q a b 2| + (2*n+1)*|delta q a b 1| := by
  obtain ⟨h0,h1,h2⟩ := transport h ha hb hp.1
  have hn := pow_pos h.1 n
  by_contra! hc
  have hsmall : Close q (rest a n) (rest b n) := by
    refine ⟨h0, ?_, ?_⟩
    · apply le_of_mul_le_mul_left _ hn
      rw [← abs_of_pos hn, ← abs_mul, h1, abs_of_pos hn]
      linarith only [hc, abs_nonneg (delta q a b 2),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg (delta q a b 1))]
    · apply le_of_mul_le_mul_left _ hn
      rw [← abs_of_pos hn, ← abs_mul, h2, abs_of_pos hn]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2*n by positivity)]
      linarith only [hc, abs_nonneg (delta q a b 1)]
  exact hp.2 (decode h (reach_rest h ha n) hsmall)

theorem recover (h : Plastic q) (ha : Normal q a) (hb : Normal q b)
    (he : |delta q a b 2| + (2*n+1)*|delta q a b 1| ≤ q^n / 100000) :
    Agree a b (n+1) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hi' := Nat.le_of_lt_succ hi
    by_contra hne
    have hp : FirstDiff a b i :=
      ⟨fun j hj => ih j hj (lt_trans hj hi),hne⟩
    have hq := pow_le_pow_of_le_one h.1.le (plastic_lt h).le hi'
    have hm := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi')
      (abs_nonneg (delta q a b 1))
    linarith only [precision h ha hb hp,hq,hm,he]

theorem identify (h : Plastic q) (ha : Normal q a) (hb : Normal q b)
    (h1 : moment q a 1 = moment q b 1) (h2 : moment q a 2 = moment q b 2) : a = b := by
  funext i
  apply recover h ha hb (n := i) _ i (Nat.lt_succ_self i)
  simp only [delta,h1,h2,sub_self,abs_zero,mul_zero,add_zero]
  exact div_nonneg (pow_nonneg h.1.le _) (by norm_num)

theorem forward_bounds (h : Plastic q) (ha : Normal q a) (hb : Normal q b)
    (hp : Agree a b n) :
    |delta q a b 1| ≤ 1258/100 * q^n ∧
    |delta q a b 2 - 2*n*delta q a b 1| ≤ 902/10 * q^n := by
  obtain ⟨_,h1,h2⟩ := transport h ha hb hp
  have ht (k : ℕ) := delta_cap h (rest a n) (rest b n) k
  constructor
  · rw [← h1, abs_mul, abs_of_pos (pow_pos h.1 n), mul_comm]
    exact mul_le_mul_of_nonneg_right ((ht 1).trans (full_caps h).1) (pow_nonneg h.1.le _)
  · rw [← h2, abs_mul, abs_of_pos (pow_pos h.1 n), mul_comm]
    exact mul_le_mul_of_nonneg_right ((ht 2).trans (full_caps h).2) (pow_nonneg h.1.le _)

theorem fixed_mean (h : Plastic q) (ha : Normal q a) (hb : Normal q b)
    (hp : FirstDiff a b n) (he : moment q a 1 = moment q b 1) :
    q^n / 100000 < |delta q a b 2| ∧ |delta q a b 2| ≤ 902/10 * q^n := by
  have hz : delta q a b 1 = 0 := sub_eq_zero.mpr he
  simpa only [hz,abs_zero,mul_zero,add_zero,sub_zero] using
    And.intro (precision h ha hb hp) (forward_bounds h ha hb hp.1).2

end Renewal
