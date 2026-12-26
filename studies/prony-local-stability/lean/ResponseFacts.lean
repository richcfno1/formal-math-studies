import Attainment

noncomputable section
namespace Prony
open Finset

variable {n : ℕ} {x a v : Fin n → ℝ} {m p q : ℕ → ℝ} {L U : ℝ}

variable {t : ℝ} {i j : Fin n}

theorem outside_ne (hL : 0 ≤ L) (hx : Rule L U m x a) (ht : 0 ≤ t) (i : Fin n) :
    outside x i t ≠ 0 := by
  apply div_ne_zero _ (cardPoly_ne hx.mono.injective i)
  rw [cardPoly, Polynomial.eval_prod]
  apply prod_ne_zero_iff.mpr
  intro k _
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact (add_pos_of_nonneg_of_pos ht (hL.trans_lt (hx.left k))).ne'

theorem resp_term (t z : ℝ) (x a : Fin n → ℝ) :
    response x a t z =
      ∑ k, ((t+z) / (x k - z)) * ((outside x k t)^2 / a k) := by
  rw [response, kernel, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [div_mul_div_comm, mul_div_assoc]

theorem gap_ne (hx : Rule L U m x a) (hij : i.val + 1 = j.val)
    {z : ℝ} (hz : z ∈ Set.Ioo (x i) (x j)) (k : Fin n) : x k ≠ z := by
  rcases le_or_gt k i with h | h
  · exact ((hx.mono.monotone h).trans_lt hz.1).ne
  · have hj : j ≤ k := by omega
    exact (hz.2.trans_le (hx.mono.monotone hj)).ne'

theorem resp_strict (hL : 0 ≤ L) (hx : Rule L U m x a) (ht : 0 ≤ t)
    (hij : i.val + 1 = j.val) :
    StrictMonoOn (response x a t) (Set.Ioo (x i) (x j)) := by
  intro u hu v hv huv
  rw [resp_term, resp_term]
  refine sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨i⟩) fun k _ => ?_
  have hh : 0 < (x k - u) * (x k - v) := by
    rcases le_or_gt k i with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr ((hx.mono.monotone h).trans_lt hu.1))
        (sub_neg.mpr ((hx.mono.monotone h).trans_lt hv.1))
    · have hj : j ≤ k := by omega
      exact mul_pos (sub_pos.mpr (hu.2.trans_le (hx.mono.monotone hj)))
        (sub_pos.mpr (hv.2.trans_le (hx.mono.monotone hj)))
  apply mul_lt_mul_of_pos_right _ (div_pos (sq_pos_of_ne_zero (outside_ne hL hx ht k)) (hx.mass k))
  apply sub_pos.mp
  have he : (t + v) / (x k - v) - (t + u) / (x k - u) =
      (v-u) * (t + x k) / ((x k-u)*(x k-v)) := by
    have h₁ := sub_ne_zero.mpr (gap_ne hx hij hu k)
    have h₂ := sub_ne_zero.mpr (gap_ne hx hij hv k)
    field_simp
    ring
  rw [he]
  exact div_pos (mul_pos (sub_pos.mpr huv) (add_pos_of_nonneg_of_pos ht (hL.trans_lt (hx.left k)))) hh

end Prony
