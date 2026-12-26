import Detector
import Radius
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
The moving Hankel pencil of a geometric moment perturbation has a secular
equation in the cardinal basis. The shifted diagonal can have either sign.
-/

noncomputable section
namespace Prony
open Finset Matrix

variable {n : ℕ} {L U : ℝ} {m p : ℕ → ℝ} {x a : Fin n → ℝ}

theorem outside_monomial (hx : Function.Injective x) (j : Fin n) (t : ℝ) :
    (∑ i, x i ^ j.val * outside x i t) = (-t) ^ j.val := by
  have h (r : ℝ) : value (Pi.single j 1) r = r ^ j.val := by
    simp [value, Pi.single_apply]
  simpa only [h] using (interpolate_value hx (Pi.single j 1) t).symm

/-- The determinant lemma in the diagonal basis. No definiteness of the
unperturbed form is required. -/
theorem rank_one_det (hg : Gram m x a) (hx : Function.Injective x) (ha : ∀ i, a i ≠ 0)
    (c t : ℝ) (he : ∀ k, p k = m k - c * (-t)^k) :
    (momentMatrix n p).det = (momentMatrix n m).det * (1 - c * kernel x a t) := by
  let u (i : Fin n) := -c * outside x i t / a i
  let v (i : Fin n) := outside x i t
  let V := vandermonde x
  have hleft (j : Fin n) :
      (Vᵀ * (diagonal a * replicateCol Unit u)) j () = -c * (-t)^j.val := by
    rw [Matrix.mul_apply, ← outside_monomial hx, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [transpose_apply, diagonal_mul, replicateCol_apply]
    unfold V u
    rw [vandermonde_apply, mul_div_cancel₀ _ (ha i)]
    ring
  have hright (j : Fin n) :
      (replicateRow Unit v * V) () j = (-t)^j.val := by
    rw [Matrix.mul_apply, ← outside_monomial hx]
    refine sum_congr rfl fun i _ => ?_
    rw [replicateRow_apply, mul_comm]
    rfl
  have hbase : Vᵀ * (diagonal a * V) = momentMatrix n m := by
    ext i j
    rw [momentMatrix, of_apply, hg, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    unfold V
    rw [transpose_apply, diagonal_mul, vandermonde_apply, vandermonde_apply, pow_add]
    ring
  have hfac : momentMatrix n p =
      Vᵀ * (diagonal a * ((1 + replicateCol Unit u * replicateRow Unit v) * V)) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_add, hbase,
      Matrix.mul_assoc (replicateCol Unit u), ← Matrix.mul_assoc (diagonal a),
      ← Matrix.mul_assoc Vᵀ]
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique]
    change p (i.val + j.val) = m (i.val + j.val) +
      (Vᵀ * (diagonal a * replicateCol Unit u)) i () * (replicateRow Unit v * V) () j
    rw [hleft, hright, he, pow_add]
    ring
  have hdot : v ⬝ᵥ u = - (c * kernel x a t) := by
    rw [dotProduct, kernel, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold u v
    ring
  rw [hfac, det_mul, det_mul, det_mul, det_one_add_replicateCol_mul_replicateRow,
    hdot, det_transpose, det_diagonal, det_gram hg]
  unfold V
  ring

/-- Away from the original poles the full pencil update is a scalar factor. -/
theorem secular (hx : Rule L U m x a) {z : ℝ} (hz : ∀ i, x i ≠ z) (e t : ℝ) :
    (momentMatrix n (lower z (low m (budget e t)))).det =
      (momentMatrix n (lower z m)).det *
        (1 - e * (t+z) * kernel x (fun i => (x i - z) * a i) t) :=
  rank_one_det (lower_gram_exact z hx.exactness) hx.mono.injective
    (fun i => mul_ne_zero (sub_ne_zero.mpr (hz i)) (hx.mass i).ne')
    (e * (t+z)) t (low_rank z e t m)

end Prony
