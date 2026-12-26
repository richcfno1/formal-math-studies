import Box
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Prony
open Finset

variable {n : ℕ} {x a v : Fin n → ℝ} {m p q : ℕ → ℝ} {L U : ℝ}

/-- The usual cardinal value at the external point -t. -/
def outside (x : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (cardPoly x i).eval t / (cardPoly x i).eval (-x i)

/-- Diagonal reproducing kernel at -t for the indicated masses. -/
def kernel (x a : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (outside x i t)^2 / a i

theorem interpolate_value (hx : Function.Injective x) (v : Fin n → ℝ) (t : ℝ) :
    value v (-t) = ∑ i, value v (x i) * outside x i t := by
  obtain ⟨c, rfl⟩ := synth_surjective hx v
  rw [value_synth, neg_neg]
  refine sum_congr rfl fun i _ => ?_
  rw [value_pivot, outside, mul_assoc, mul_div_cancel₀ _ (cardPoly_ne hx i)]

theorem kernel_square (h : Gram m x a) (hx : Function.Injective x) (ha : ∀ i, 0 < a i)
    (t : ℝ) (v : Fin n → ℝ) :
    (value v (-t))^2 ≤ kernel x a t * form m v := by
  rw [interpolate_value hx, gram_eval h]
  let f (i : Fin n) := outside x i t / Real.sqrt (a i)
  let g (i : Fin n) := value v (x i) * Real.sqrt (a i)
  have hf (i : Fin n) : f i ^ 2 = (outside x i t)^2 / a i := by
    unfold f
    rw [div_pow, Real.sq_sqrt (ha i).le]
  have hg (i : Fin n) : g i ^ 2 = a i * value v (x i)^2 := by
    unfold g
    rw [mul_pow, Real.sq_sqrt (ha i).le, mul_comm]
  have hfg (i : Fin n) : f i * g i = value v (x i) * outside x i t := by
    have hs := (Real.sqrt_pos.mpr (ha i)).ne'
    unfold f g
    field_simp
  simpa only [kernel, hf, hg, hfg] using sum_mul_sq_le_sq_mul_sq univ f g

theorem kernel_attained (h : Gram m x a) (hx : Function.Injective x) (ha : ∀ i, 0 < a i)
    (t : ℝ) :
    ∃ v : Fin n → ℝ, value v (-t) = kernel x a t ∧ form m v = kernel x a t := by
  let c (i : Fin n) := outside x i t / a i / (cardPoly x i).eval (-x i)
  have hv (i : Fin n) : value (synth x c) (x i) = outside x i t / a i := by
    unfold c
    rw [value_pivot, div_mul_cancel₀ _ (cardPoly_ne hx i)]
  refine ⟨synth x c, ?_, ?_⟩
  · rw [interpolate_value hx]
    refine sum_congr rfl fun i _ => ?_
    rw [hv, div_mul_eq_mul_div, sq]
  · rw [gram_eval h]
    refine sum_congr rfl fun i _ => ?_
    rw [hv]
    have := (ha i).ne'
    field_simp

theorem rank_test (h : Gram m x a) (hx : Function.Injective x) (ha : ∀ i, 0 < a i)
    {r t : ℝ} (he : ∀ k, q k = m k - r * (-t)^k) :
    PD n q ↔ r * kernel x a t < 1 := by
  have eq (v : Fin n → ℝ) : form m v - form q v = r * (value v (-t))^2 := by
    rw [form_sub, value, sq, sum_mul_sum]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [he, pow_add]
    ring
  rcases le_total r 0 with hr | hr
  · have hk : 0 ≤ kernel x a t :=
      sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (ha i).le
    have hp : PD n q := by
      intro v hv
      exact (gram_pd h hx ha v hv).trans_le (sub_nonpos.mp
        ((eq v).le.trans (mul_nonpos_of_nonpos_of_nonneg hr (sq_nonneg _))))
    exact iff_of_true hp ((mul_nonpos_of_nonpos_of_nonneg hr hk).trans_lt zero_lt_one)
  constructor
  · intro hq
    by_contra! hge
    have hk : 0 < kernel x a t := by
      by_contra! hle
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr hle)) (lt_of_lt_of_le zero_lt_one hge)
    obtain ⟨v, hv, hv'⟩ := kernel_attained h hx ha t
    have hne : v ≠ 0 := by
      intro hv0
      rw [hv0] at hv
      exact hk.ne (by simpa [value] using hv)
    have ht := eq v
    rw [hv, hv', sq, ← mul_assoc] at ht
    linarith only [ht, hq v hne, mul_le_mul_of_nonneg_right hge hk.le]
  · intro hlt v hv
    have hpos := gram_pd h hx ha v hv
    have hb := mul_le_mul_of_nonneg_left (kernel_square h hx ha t v) hr
    rw [← mul_assoc] at hb
    linarith only [hb, mul_lt_mul_of_pos_right hlt hpos, eq v]

/-- The case t = 1 is a uniform absolute error bound in every moment. -/
def budget (e t : ℝ) (k : ℕ) : ℝ := e * t^k

theorem low_rank (L e t : ℝ) (m : ℕ → ℝ) (k : ℕ) :
    lower L (low m (budget e t)) k = lower L m k - e * (t+L) * (-t)^k := by
  unfold lower low budget
  rw [pow_succ, pow_succ, neg_pow]
  ring

theorem high_rank (U e t : ℝ) (m : ℕ → ℝ) (k : ℕ) :
    upper U (high m (budget e t)) k = upper U m k - e * (t+U) * (-t)^k := by
  unfold upper high budget
  rw [pow_succ, pow_succ, neg_pow]
  ring

/-- Both strict inequalities are necessary. Equality already loses an interior rule. -/
theorem exact_radius (hn : 0 < n) (hL : 0 ≤ L) (hLU : L < U)
    (hx : Rule L U m x a) {e t : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) :
    Robust n L U m (budget e t) ↔
      e * (t+L) * kernel x (fun i => (x i - L) * a i) t < 1 ∧
      e * (t+U) * kernel x (fun i => (U - x i) * a i) t < 1 := by
  rw [robust_test (d := budget e t) hn hL hLU hx (fun k _ => mul_nonneg he (pow_nonneg ht k))]
  exact and_congr
    (rank_test (lower_gram hx) hx.mono.injective
      (fun i => mul_pos (sub_pos.mpr (hx.left i)) (hx.mass i))
      (low_rank L e t m))
    (rank_test (upper_gram hx) hx.mono.injective
      (fun i => mul_pos (sub_pos.mpr (hx.right i)) (hx.mass i))
      (high_rank U e t m))

end Prony
