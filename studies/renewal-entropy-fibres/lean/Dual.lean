import Limits

/-!
# Quadratic tests on a signed renewal tail

The cost of a test is evaluated backwards from its larger root. Beyond
that root all coefficients are nonnegative in the shifted coordinates,
so two universal moment caps suffice.
-/

noncomputable section
namespace Renewal

def quad (u v x : ℝ) : ℝ := (x-u)*(x-v)

def test (q : ℝ) (a b : Mask) (u v x : ℝ) : ℝ :=
  delta q a b 2 + (2*x-u-v)*delta q a b 1 + quad u v x * delta q a b 0

def cost (u v x : ℝ) : ℕ → ℝ
  | 0 => 902/10 + (v-u)*(1258/100)
  | n+1 => (151/200) * (|quad u v (x+1)| + cost u v (x+1) n)

variable {q u v x : ℝ} {a b : Mask}

theorem test_step (h : Plastic q) (a b : Mask) (u v x : ℝ) :
    test q a b u v x = q * (quad u v (x+1) * (bit a 0 - bit b 0) +
      test q (rest a 1) (rest b 1) u v (x+1)) := by
  unfold test quad delta
  rw [moment_two_step h a, moment_two_step h b, moment_one_step h a, moment_one_step h b,
    moment_zero_step h a, moment_zero_step h b]
  ring

theorem test_cost (h : Plastic q) (hu : u ≤ v) {n : ℕ}
    (he : x + n = v) (a b : Mask) : |test q a b u v x| ≤ cost u v x n := by
  induction n generalizing x a b with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at he
    rw [he, test, quad, sub_self, mul_zero, zero_mul, add_zero,
      show 2*v-u-v = v-u by ring, cost]
    refine (abs_add_le _ _).trans (add_le_add
      ((delta_cap h a b 2).trans (full_caps h).2) ?_)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu)]
    exact mul_le_mul_of_nonneg_left ((delta_cap h a b 1).trans (full_caps h).1) (sub_nonneg.mpr hu)
  | succ n ih =>
    rw [test_step h, cost, abs_mul, abs_of_pos h.1]
    have hq : q ≤ 151/200 := by linarith [(plastic_bracket h).2]
    have hn : (x+1) + (n:ℝ) = v := by push_cast at he; linarith
    refine mul_le_mul hq ((abs_add_le _ _).trans
      (add_le_add ?_ (ih hn _ _))) (abs_nonneg _) (by norm_num)
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [(bit_range a 0).1, (bit_range a 0).2,
      (bit_range b 0).1, (bit_range b 0).2]

def weight (q : ℝ) (a b : Mask) (i : ℕ) : ℝ := q^i * (bit a i - bit b i)

def cut (q : ℝ) (a b : Mask) (u v : ℝ) : ℝ :=
  quad u v 0 * weight q a b 0 + quad u v 1 * weight q a b 1 +
  quad u v 2 * weight q a b 2 + quad u v 3 * weight q a b 3 +
  quad u v 4 * weight q a b 4 + quad u v 5 * weight q a b 5 +
  quad u v 6 * weight q a b 6

theorem test_split (h : Plastic q) (a b : Mask) (u v : ℝ) :
    test q a b u v (-1) = q * (cut q a b u v +
      q^6 * test q (rest a 7) (rest b 7) u v 6) := by
  rw [test_step h, test_step h, test_step h, test_step h,
    test_step h, test_step h, test_step h]
  unfold cut weight
  have hd (w : Mask) (i : ℕ) : bit (rest w i) 0 = bit w i := rfl
  simp only [rest_add, hd]
  norm_num
  ring_nf
  simp

def Close (q : ℝ) (a b : Mask) : Prop :=
  delta q a b 0 = 0 ∧ |delta q a b 1| ≤ 1/100000 ∧ |delta q a b 2| ≤ 1/100000

theorem cut_bound (h : Plastic q) (hd : Close q a b) (hu : u ≤ v) {n : ℕ}
    (he : 6 + (n:ℝ) = v) (hs : |2*(-1)-u-v| ≤ 50) :
    |cut q a b u v| ≤ 1/1000 + (151/200)^6 * cost u v 6 n := by
  have hsmall : |test q a b u v (-1)| ≤ q * (1/1000) := by
    rw [test, hd.1, mul_zero, add_zero]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hmul := mul_le_mul hs hd.2.1 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 50)
    linarith only [hd.2.2, hmul, (plastic_bracket h).1]
  rw [test_split h, abs_mul, abs_of_pos h.1] at hsmall
  have hsum := le_of_mul_le_mul_left hsmall h.1
  have htail := test_cost h hu he (rest a 7) (rest b 7)
  have hq : q ≤ 151/200 := by linarith [(plastic_bracket h).2]
  let T := test q (rest a 7) (rest b 7) u v 6
  have ht : |q^6 * T| ≤ (151/200)^6 * cost u v 6 n := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg h.1.le _)]
    exact mul_le_mul (pow_le_pow_left₀ h.1.le hq 6) htail (abs_nonneg _) (by positivity)
  calc
    _ = |cut q a b u v + q^6*T - q^6*T| := by rw [add_sub_cancel_right]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hsum ht)

end Renewal
