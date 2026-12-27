import Endpoint
import SpineSharp

/-!
Equality in the endpoint information bound for regular weighted hosts.
The ratio of the moment to its random benchmark becomes a power moment of
the endpoint density. The logarithmic tangent is strict away from its
contact value, but only positive endpoint weights enter the equality test.
-/

namespace Theta
open Real

variable {V : Type} [Fintype V]

theorem chain_regular (W : Host V) (hr : ∀ x, deg W x = p W) (hp : 0 < p W)
    (n : ℕ) (f : V → ℝ) (x : V) :
    chain W n f x = walk W n f x / p W ^ n := by
  induction n generalizing x with
  | zero => simp [chain, walk]
  | succ n ih =>
    rw [chain, trans, hr, ite_eq_right hp.ne', walk, pow_succ, ← div_div]
    simp only [step, ih, div_eq_mul_inv, ← mul_assoc, avg_mul_right]

variable [Nonempty V]

theorem joint_regular (W : Host V) (s : Spine) (hr : ∀ x, deg W x = p W)
    (hp : 0 < p W) (x y : V) :
    joint W s x y = path W (len s - 1) x y / p W ^ len s := by
  have h := path_test W (len s - 1) (fun u => pinWeight u y) x
  rw [Nat.sub_add_cancel (len_pos s)] at h
  rw [joint, hr, div_self hp.ne', one_mul, chain_regular W hr hp, ← h]
  classical
  simp only [avg, pinWeight, mul_ite, mul_zero, Fintype.sum_ite_eq']
  rw [mul_div_cancel_right₀ _ (show (Fintype.card V : ℝ) ≠ 0 from
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem regular_joint_moment (W : Host V) (s : Spine) (r : ℕ)
    (hr : ∀ x, deg W x = p W) (hp : 0 < p W) :
    moment W s r / (p W ^ (len s + extra s)) ^ r =
      avg (fun x => avg fun y => joint W s x y ^ r) := by
  have hk (x y : V) : kernel W s x y = p W ^ (len s + extra s) * joint W s x y := by
    rw [regular_kernel W hr, joint_regular W s hr hp, pow_add, mul_comm (p W ^ len s),
      mul_assoc, mul_div_cancel₀ _ (pow_pos hp _).ne']
  simp only [moment, hk, mul_pow, avg_mul]
  exact mul_div_cancel_left₀ _ (pow_pos (pow_pos hp _) _).ne'

/-- The logarithmic tangent in a form that remembers the contact point. -/
theorem renyi_tangent {A q : ℝ} (ha : 0 < A) (hq : 0 ≤ q) (m : ℕ) :
    0 ≤ q ^ (m + 2) - q * A -
      A * ((m + 1 : ℝ) * (q * log q) - q * log A) ∧
    (q ^ (m + 2) - q * A - A * ((m + 1 : ℝ) * (q * log q) - q * log A) = 0 →
      q = 0 ∨ q ^ (m + 1) = A) := by
  rcases hq.eq_or_lt with h | h
  · simp [← h]
  by_cases he : q ^ (m + 1) = A
  · refine ⟨?_, fun _ => Or.inr he⟩
    rw [← he, log_pow, Nat.cast_add, Nat.cast_one, pow_succ q (m+1)]
    linarith only
  have hs := log_lt_sub_one_of_pos (div_pos (pow_pos h (m+1)) ha)
    (fun h' => he ((div_eq_one_iff_eq ha.ne').mp h'))
  rw [log_div (pow_pos h _).ne' ha.ne', log_pow, Nat.cast_add, Nat.cast_one] at hs
  have h₁ := mul_lt_mul_of_pos_left hs ha
  rw [mul_sub A (_ / _), mul_div_cancel₀ _ ha.ne'] at h₁
  have h₂ := mul_lt_mul_of_pos_left h₁ h
  rw [pow_succ q (m+1)]
  constructor
  · linarith only [h₂]
  · intro hzero
    exfalso
    linarith only [h₂, hzero]

/-- For a nonnegative density of mean one, equality holds precisely when
the density is constant on its positive support. -/
theorem renyi_density (q : V → ℝ) (hq : ∀ x, 0 ≤ q x) (havg : avg q = 1) (m : ℕ) :
    log (avg fun x => q x ^ (m + 2)) =
        (m + 1 : ℝ) * avg (fun x => q x * log (q x)) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x, q x = 0 ∨ q x = c := by
  constructor
  · intro he
    have hex : ∃ x, 0 < q x := by
      by_contra h
      have hb := avg_mono (f := q) (g := fun _ => 0)
        (fun x => le_of_not_gt fun hx => h ⟨x, hx⟩)
      rw [havg, avg_const] at hb
      exact zero_lt_one.not_ge hb
    obtain ⟨a, ha⟩ := hex
    let A := avg fun x => q x ^ (m + 2)
    have hA : 0 < A := avg_pos_at (f := fun x => q x ^ (m + 2))
      (fun x => pow_nonneg (hq x) _) (pow_pos ha _)
    let D := fun x => q x ^ (m + 2) - q x * A -
      A * ((m + 1 : ℝ) * (q x * log (q x)) - q x * log A)
    have hd (x : V) : 0 ≤ D x := (renyi_tangent hA (hq x) m).1
    have hav : avg D = 0 := by
      unfold D
      rw [avg_sub, avg_sub, avg_mul_right q A, avg_mul, avg_sub, avg_mul,
        avg_mul_right q (log A), havg, ← he]
      change A - 1 * A - A * (log A - 1 * log A) = 0
      ring
    have hs (x : V) : q x = 0 ∨ q x ^ (m + 1) = A := by
      apply (renyi_tangent hA (hq x) m).2
      exact le_antisymm (le_of_not_gt fun hpos =>
        hav.le.not_gt (avg_pos_at hd (x := x) hpos)) (hd x)
    refine ⟨q a, ha, fun x => (hs x).imp_right fun hx => ?_⟩
    exact (pow_left_inj₀ (hq x) ha.le (Nat.succ_ne_zero m)).mp
      (hx.trans ((hs a).resolve_left ha.ne').symm)
  · rintro ⟨c, hc, h⟩
    have hpow (x : V) : q x ^ (m + 2) = q x * c ^ (m + 1) := by
      rcases h x with hx | hx
      · simp [hx]
      · rw [hx, pow_succ' c (m + 1)]
    have hlog (x : V) : q x * log (q x) = q x * log c := by
      rcases h x with hx | hx <;> simp [hx]
    simp only [hpow, hlog, avg_mul_right, havg, one_mul, log_pow,
      Nat.cast_add, Nat.cast_one]

theorem renyi_equality (W : Host V) (s : Spine) (m : ℕ) (hr : ∀ x, deg W x = p W)
    (hp : 0 < p W) :
    log (moment W s (m + 2) / (p W ^ (len s + extra s)) ^ (m + 2)) =
        (m + 1 : ℝ) * jointKL W s ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x y, joint W s x y = 0 ∨ joint W s x y = c := by
  rw [regular_joint_moment W s (m + 2) hr hp, jointKL, ← avg_pair, ← avg_pair]
  rw [renyi_density (fun z : V × V => joint W s z.1 z.2)
    (fun z => joint_nonneg W s z.1 z.2)
    ((avg_pair (joint W s)).trans (joint_avg W s hp))]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun x y => h (x, y)⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun z => h z.1 z.2⟩

end Theta
