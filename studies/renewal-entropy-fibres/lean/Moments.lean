import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The reciprocal plastic number and renewal data

A digit at index `i` selects the return length `i+1`.
Moment zero is the renewal equation's left side.
-/

noncomputable section
namespace Renewal

def Plastic (q : ℝ) : Prop := 0 < q ∧ q^2 + q^3 = 1

theorem plastic_exists : ∃ q, Plastic q := by
  have hc : Continuous (fun x : ℝ => x^2 + x^3) :=
    (continuous_id.pow 2).add (continuous_id.pow 3)
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc (show (1/2 : ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (1 : ℝ) ∈ Set.Icc ((1/2)^2 + (1/2)^3) (1^2+1^3) from
      ⟨by norm_num, by norm_num⟩)
  exact ⟨q, lt_of_lt_of_le (by norm_num) hq.1, he⟩

theorem cubic_increasing : StrictMonoOn (fun x : ℝ => x^2 + x^3) (Set.Ici 0) := by
  intro x hx y _ h
  exact add_lt_add (pow_lt_pow_left₀ h hx (by decide)) (pow_lt_pow_left₀ h hx (by decide))

variable {q : ℝ}

theorem plastic_unique {r : ℝ} (h : Plastic q) (h' : Plastic r) : q = r :=
  cubic_increasing.injOn h.1.le h'.1.le (h.2.trans h'.2.symm)

theorem plastic_bracket (h : Plastic q) :
    7548776 / 10000000 ≤ q ∧ q ≤ 7548777 / 10000000 := by
  constructor
  · by_contra! he
    have hc := cubic_increasing h.1.le (Set.mem_Ici.mpr (by positivity)) he
    change q^2 + q^3 < _ at hc
    rw [h.2] at hc
    norm_num at hc
  · by_contra! he
    have hc := cubic_increasing (Set.mem_Ici.mpr (by positivity)) h.1.le he
    change _ < q^2 + q^3 at hc
    rw [h.2] at hc
    norm_num at hc

theorem plastic_lt (h : Plastic q) : q < 1 := by linarith [(plastic_bracket h).2]

abbrev Mask := ℕ → Bool

def bit (a : Mask) (i : ℕ) : ℝ := if a i then 1 else 0

def rest (a : Mask) (i : ℕ) : Mask := fun j => a (i+j)

def term (q : ℝ) (a : Mask) (k i : ℕ) : ℝ :=
  ((i+1 : ℕ) : ℝ)^k * q^(i+1) * bit a i

def moment (q : ℝ) (a : Mask) (k : ℕ) : ℝ := ∑' i, term q a k i

def Normal (q : ℝ) (a : Mask) : Prop := moment q a 0 = 1

def delta (q : ℝ) (a b : Mask) (k : ℕ) : ℝ := moment q a k - moment q b k

theorem bit_range (a : Mask) (i : ℕ) : 0 ≤ bit a i ∧ bit a i ≤ 1 := by
  unfold bit
  split <;> simp

theorem rest_zero (a : Mask) : rest a 0 = a := by funext i; simp [rest]

theorem rest_add (a : Mask) (i j : ℕ) : rest (rest a i) j = rest a (i+j) := by
  funext n
  simp only [rest, Nat.add_assoc]

theorem term_nonneg (h : Plastic q) (a : Mask) (k i : ℕ) : 0 ≤ term q a k i :=
  mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h.1.le _)) (bit_range a i).1

set_option maxHeartbeats 650000 in
theorem term_summable (h : Plastic q) (a : Mask) (k : ℕ) : Summable (term q a k) := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos h.1]; exact plastic_lt h
  have hs : Summable (fun i : ℕ => ((i+1 : ℕ) : ℝ)^k * q^(i+1)) :=
    (summable_nat_add_iff (f := fun i : ℕ => (i:ℝ)^k * q^i) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one k hq)
  refine Summable.of_nonneg_of_le (term_nonneg h a k) ?_ hs
  intro i
  unfold term
  exact mul_le_of_le_one_right (mul_nonneg (by positivity) (pow_nonneg h.1.le _)) (bit_range a i).2

theorem moment_nonneg (h : Plastic q) (a : Mask) (k : ℕ) : 0 ≤ moment q a k :=
  tsum_nonneg (term_nonneg h a k)

theorem moment_zero_step (h : Plastic q) (a : Mask) :
    moment q a 0 = q * (bit a 0 + moment q (rest a 1) 0) := by
  unfold moment
  rw [(term_summable h a 0).tsum_eq_zero_add, mul_add,
    ← (term_summable h (rest a 1) 0).tsum_mul_left]
  congr 1
  · simp [term]
  apply tsum_congr
  intro i
  simp only [term, pow_zero, one_mul, pow_succ q (i+1), bit, rest, Nat.add_comm 1 i]
  ring

theorem moment_one_step (h : Plastic q) (a : Mask) :
    moment q a 1 = moment q a 0 + q * moment q (rest a 1) 1 := by
  unfold moment
  rw [(term_summable h a 1).tsum_eq_zero_add, (term_summable h a 0).tsum_eq_zero_add,
    add_assoc, ← (term_summable h (rest a 1) 1).tsum_mul_left,
    ← ((summable_nat_add_iff 1).mpr (term_summable h a 0)).tsum_add
      ((term_summable h (rest a 1) 1).mul_left q)]
  congr 1
  · simp [term]
  apply tsum_congr
  intro i
  simp only [term, pow_zero, pow_one, Nat.cast_add, Nat.cast_one, pow_succ q (i+1),
    bit, rest, Nat.add_comm 1 i]
  ring

theorem moment_two_step (h : Plastic q) (a : Mask) :
    moment q a 2 = moment q a 0 + q * (2 * moment q (rest a 1) 1 + moment q (rest a 1) 2) := by
  have h1 := term_summable h (rest a 1) 1
  have h2 := term_summable h (rest a 1) 2
  have hs := (h1.mul_left 2).add h2
  unfold moment
  rw [(term_summable h a 2).tsum_eq_zero_add, (term_summable h a 0).tsum_eq_zero_add,
    add_assoc, ← h1.tsum_mul_left, ← (h1.mul_left 2).tsum_add h2, ← hs.tsum_mul_left,
    ← ((summable_nat_add_iff 1).mpr (term_summable h a 0)).tsum_add (hs.mul_left q)]
  congr 1
  · simp [term]
  apply tsum_congr
  intro i
  simp only [term, pow_zero, pow_one, Nat.cast_add, Nat.cast_one, pow_succ q (i+1),
    bit, rest, Nat.add_comm 1 i]
  ring

end Renewal
