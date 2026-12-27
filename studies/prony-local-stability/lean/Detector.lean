import Quadrature
import Envelope
import Mathlib.LinearAlgebra.Vandermonde

/-!
A sign test for membership in a union of disjoint closed node ranges.
The two determinants are computed directly from the endpoint moments.
-/

noncomputable section
namespace Prony
open Finset Matrix

variable {n : ℕ} {L U : ℝ} {m p : ℕ → ℝ} {x a y b : Fin n → ℝ}

/-- Vandermonde factorization for arbitrary signed diagonal weights. -/
theorem det_gram (hg : Gram m x a) :
    (momentMatrix n m).det = (vandermonde x).det ^ 2 * ∏ i, a i := by
  have he : momentMatrix n m =
      (vandermonde x)ᵀ * (diagonal a * vandermonde x) := by
    ext i j
    rw [momentMatrix, of_apply, hg, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [transpose_apply, diagonal_mul, vandermonde_apply, vandermonde_apply, pow_add]
    ring
  rw [he, det_mul, det_mul, det_transpose, det_diagonal]
  ring

theorem rule_gram (hx : Rule L U m x a) : Gram m x a :=
  fun i j => hx.exactness (i.val + j.val) (by omega)

theorem det_rule_pos (hx : Rule L U m x a) : 0 < (momentMatrix n m).det := by
  rw [det_gram (rule_gram hx)]
  exact mul_pos (sq_pos_of_ne_zero (det_vandermonde_ne_zero_iff.mpr hx.mono.injective))
    (prod_pos fun i _ => hx.mass i)

/-- The determinant pencil vanishes exactly at the quadrature nodes. -/
theorem det_lower (hx : Rule L U m x a) (z : ℝ) :
    (momentMatrix n (lower z m)).det = (momentMatrix n m).det * ∏ i, (x i - z) := by
  rw [det_gram (lower_gram_exact z hx.exactness), prod_mul_distrib, det_gram (rule_gram hx)]
  ring

theorem det_lower_zero (hx : Rule L U m x a) (z : ℝ) :
    (momentMatrix n (lower z m)).det = 0 ↔ ∃ i, x i = z := by
  rw [det_lower hx, mul_eq_zero, or_iff_right (det_rule_pos hx).ne']
  simp [prod_eq_zero_iff, sub_eq_zero]

theorem det_pair (hx : Rule L U m x a) (hy : Rule L U p y b) (z : ℝ) :
    (momentMatrix n (lower z m)).det * (momentMatrix n (lower z p)).det =
      ((momentMatrix n m).det * (momentMatrix n p).det) *
        ∏ i, ((x i - z) * (y i - z)) := by
  rw [det_lower hx, det_lower hy, prod_mul_distrib, mul_mul_mul_comm]

theorem off_range_pos (hxy : ∀ i, x i ≤ y i) (hsep : ∀ i j, i < j → y i < x j)
    {z : ℝ} {i j : Fin n} (hl : x i ≤ z) (hr : z ≤ y i) (hne : j ≠ i) :
    0 < (x j - z) * (y j - z) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hj := (hsep j i h).trans_le hl
    exact mul_pos_of_neg_of_neg (sub_neg.mpr ((hxy j).trans_lt hj)) (sub_neg.mpr hj)
  · have hj := hr.trans_lt (hsep i j h)
    exact mul_pos (sub_pos.mpr hj) (sub_pos.mpr (hj.trans_le (hxy j)))

/-- A single nonpositive product detects the entire union, including singleton
intervals. At most one factor pair can be nonpositive at a time. -/
theorem detect (hx : Rule L U m x a) (hy : Rule L U p y b)
    (hxy : ∀ i, x i ≤ y i) (hsep : ∀ i j, i < j → y i < x j) (z : ℝ) :
    (momentMatrix n (lower z m)).det * (momentMatrix n (lower z p)).det ≤ 0 ↔
      ∃ i, x i ≤ z ∧ z ≤ y i := by
  rw [det_pair hx hy]
  have hdet := mul_pos (det_rule_pos hx) (det_rule_pos hy)
  constructor
  · intro h
    by_contra hnone
    apply h.not_gt
    refine mul_pos hdet (prod_pos fun i _ => ?_)
    rcases lt_or_ge z (x i) with hi | hi
    · exact mul_pos (sub_pos.mpr hi) (sub_pos.mpr (hi.trans_le (hxy i)))
    · have hj := lt_of_not_ge (fun h' => hnone ⟨i, hi, h'⟩)
      exact mul_pos_of_neg_of_neg (sub_neg.mpr ((hxy i).trans_lt hj)) (sub_neg.mpr hj)
  · rintro ⟨i, hl, hr⟩
    refine mul_nonpos_of_nonneg_of_nonpos hdet.le ?_
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (sub_nonneg.mpr hr))
      (prod_pos fun j hj => off_range_pos hxy hsep hl hr (ne_of_mem_erase hj)).le

/-- Strict negativity detects the interiors of the individual ranges. -/
theorem detect_open (hx : Rule L U m x a) (hy : Rule L U p y b)
    (hxy : ∀ i, x i ≤ y i) (hsep : ∀ i j, i < j → y i < x j) (z : ℝ) :
    (momentMatrix n (lower z m)).det * (momentMatrix n (lower z p)).det < 0 ↔
      ∃ i, x i < z ∧ z < y i := by
  constructor
  · intro h
    obtain ⟨i, hl, hr⟩ := (detect hx hy hxy hsep z).mp h.le
    refine ⟨i, hl.lt_of_ne fun e => h.ne ?_, hr.lt_of_ne fun e => h.ne ?_⟩
    · rw [(det_lower_zero hx z).mpr ⟨i, e⟩, zero_mul]
    · rw [(det_lower_zero hy z).mpr ⟨i, e.symm⟩, mul_zero]
  · rintro ⟨i, hl, hr⟩
    rw [det_pair hx hy, ← mul_prod_erase _ _ (mem_univ i)]
    apply mul_neg_of_pos_of_neg (mul_pos (det_rule_pos hx) (det_rule_pos hy))
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hl) (sub_pos.mpr hr))
      (prod_pos fun j hj => off_range_pos hxy hsep hl.le hr.le (ne_of_mem_erase hj))

end Prony
