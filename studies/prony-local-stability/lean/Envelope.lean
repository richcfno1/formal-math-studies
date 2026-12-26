import CardinalBasis

noncomputable section
namespace Prony
open Finset

variable {n : ℕ} {x a v : Fin n → ℝ} {m p q : ℕ → ℝ} {L U : ℝ}

/-- Atomic presentation of a truncated Hankel form (only degrees through 2n-2). -/
def Gram (m : ℕ → ℝ) (x a : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, m (i.val + j.val) = ∑ k, a k * x k ^ (i.val + j.val)

theorem gram_eval (h : Gram m x a) (v : Fin n → ℝ) :
    form m v = ∑ k, a k * (value v (x k))^2 := by
  unfold form
  unfold Gram at h
  simp_rw [h, mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [value, sq, sum_mul_sum]
  simp_rw [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

theorem gram_pd (h : Gram m x a) (hx : Function.Injective x) (ha : ∀ i, 0 < a i) :
    PD n m := by
  intro v hv
  obtain ⟨c, rfl⟩ := synth_surjective hx v
  rw [gram_eval h]
  refine sum_pos' (fun i _ => mul_nonneg (ha i).le (sq_nonneg _)) ?_
  have hc : ∃ i, c i ≠ 0 := by
    by_contra! H
    exact hv (by rw [show c = 0 from funext H, map_zero])
  obtain ⟨i, hi⟩ := hc
  refine ⟨i, mem_univ _, mul_pos (ha i) (sq_pos_of_ne_zero ?_)⟩
  rw [value_pivot]
  exact mul_ne_zero hi (cardPoly_ne hx i)

theorem gram_reflect (h : Gram m x a) (c : Fin n → ℝ) :
    form m (synth x (fun i => |c i|)) = form m (synth x c) := by
  rw [gram_eval h, gram_eval h]
  refine sum_congr rfl fun i _ => ?_
  rw [value_pivot, value_pivot, mul_pow, mul_pow, sq_abs]

theorem form_sub (m p : ℕ → ℝ) (v : Fin n → ℝ) :
    form m v - form p v = ∑ i, ∑ j, v i * v j * (m (i.val + j.val) - p (i.val + j.val)) := by
  simp only [form, mul_sub, sum_sub_distrib]

/-- The same majorant works for every checkerboard perturbation of the base form. -/
theorem pd_envelope (h : Gram m x a) (hx : Function.Injective x) (hp : ∀ i, 0 ≤ x i)
    (hq : PD n q)
    (he : ∀ i j : Fin n, |m (i.val + j.val) - p (i.val + j.val)| ≤
        (-1 : ℝ)^(i.val + j.val) * (m (i.val + j.val) - q (i.val + j.val))) :
    PD n p := by
  intro v hv
  obtain ⟨c, rfl⟩ := synth_surjective hx v
  let w := synth x (fun i => |c i|)
  have hw : w ≠ 0 := by
    intro hw
    have hc := synth_injective hx (show synth x (fun i => |c i|) = synth x 0 by
      rw [map_zero]; exact hw)
    apply hv
    have : c = 0 := funext fun i => abs_eq_zero.mp (congrFun hc i)
    rw [this, map_zero]
  apply lt_of_lt_of_le (hq w hw)
  suffices form m (synth x c) - form p (synth x c) ≤ form m w - form q w by
    rw [show form m w = _ from gram_reflect h c] at this
    linarith only [this]
  rw [form_sub, form_sub]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul]
  have hi : |synth x c i| ≤ (-1 : ℝ)^i.val * w i := synth_majorant hp c i
  have hj : |synth x c j| ≤ (-1 : ℝ)^j.val * w j := synth_majorant hp c j
  apply (mul_le_mul (mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)) (he i j)
    (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hi) ((abs_nonneg _).trans hj))).trans
  rw [pow_add]
  have hs (k : Fin n) : (-1 : ℝ)^k.val * (-1)^k.val = 1 := by rw [← mul_pow]; simp
  calc
    _ = ((-1 : ℝ)^i.val * (-1)^i.val) * ((-1)^j.val * (-1)^j.val) *
        (w i * w j * (m (i.val + j.val) - q (i.val + j.val))) := by ring
    _ ≤ _ := by rw [hs, hs, one_mul, one_mul]

theorem lower_gram_exact (L : ℝ) (he : ∀ k : ℕ, k < 2*n → m k = ∑ i, a i * x i ^ k) :
    Gram (lower L m) x (fun i => (x i - L) * a i) := by
  intro i j
  rw [lower, he _ (by omega), he _ (by omega), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_succ]
  ring

theorem upper_gram_exact (U : ℝ) (he : ∀ k : ℕ, k < 2*n → m k = ∑ i, a i * x i ^ k) :
    Gram (upper U m) x (fun i => (U - x i) * a i) := by
  intro i j
  rw [upper, he _ (by omega), he _ (by omega), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_succ]
  ring

theorem lower_gram (h : Rule L U m x a) :
    Gram (lower L m) x (fun i => (x i - L) * a i) :=
  lower_gram_exact L h.exactness

theorem upper_gram (h : Rule L U m x a) :
    Gram (upper U m) x (fun i => (U - x i) * a i) :=
  upper_gram_exact U h.exactness

theorem rule_pd (h : Rule L U m x a) : PD n (lower L m) ∧ PD n (upper U m) :=
  ⟨gram_pd (lower_gram h) h.mono.injective
      (fun i => mul_pos (sub_pos.mpr (h.left i)) (h.mass i)),
   gram_pd (upper_gram h) h.mono.injective
      (fun i => mul_pos (sub_pos.mpr (h.right i)) (h.mass i))⟩

end Prony
