import KemenyRatio
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# From the coefficient ratio to a trace

For any row `v` of sum one let `R` have each row equal to `v`.
Multiplying two polynomial matrices gives the identity
`X det(XI + I − P + R) = (1 + X) det(XI + I − P)`.
This avoids eigenvalue factorizations and works even when `P` is defective.
-/

namespace Kemeny
open Matrix Polynomial Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {P : V → V → ℝ} {v : V → ℝ}

noncomputable def pinned (P : V → V → ℝ) (v : V → ℝ) : Matrix V V ℝ :=
  1 - Matrix.of P + replicateRow V v

/-- A formal variable added along the diagonal. -/
noncomputable def shift (A : Matrix V V ℝ) : Matrix V V ℝ[X] :=
  (C : ℝ →+* ℝ[X]).mapMatrix A + (X : ℝ[X]) • 1

theorem det_shift (P : V → V → ℝ) : (shift (1 - Matrix.of P)).det = forestPoly P := by
  unfold forestPoly charpoly
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, shift, charmatrix]
  ring

theorem shift_zero (A : Matrix V V ℝ) : (shift A).det.coeff 0 = A.det := by
  rw [coeff_zero_eq_eval_zero, shift, eval_det]
  simp

theorem shift_one (A : Matrix V V ℝ) (ha : IsUnit A.det) :
    (shift A).det.coeff 1 = A.det * A⁻¹.trace := by
  have e : shift A = (C : ℝ →+* ℝ[X]).mapMatrix A * (1 + (X : ℝ[X]) • A⁻¹.map C) := by
    rw [shift, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    change _ = _ + X • (C.mapMatrix A * C.mapMatrix A⁻¹)
    rw [← map_mul, Matrix.mul_nonsing_inv _ ha, map_one]
  rw [e, det_mul, ← RingHom.map_det, coeff_C_mul, coeff_det_one_add_X_smul_one]

theorem det_reset (hv : ∑ i, v i = 1) (t : ℝ[X]) :
    (1 + t • (C : ℝ →+* ℝ[X]).mapMatrix (replicateRow V v)).det = 1 + t := by
  have h : t • (C : ℝ →+* ℝ[X]).mapMatrix (replicateRow V v) =
      replicateCol Unit (fun _ : V => t) * replicateRow Unit (fun i => C (v i)) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct,
    ← Finset.sum_mul, ← map_sum, hv, map_one, one_mul]

theorem shift_pinned (hp : Law P) (hv : ∑ i, v i = 1) :
    (shift (pinned P v)).det * X = forestPoly P * (1 + X) := by
  let R := (C : ℝ →+* ℝ[X]).mapMatrix (replicateRow V v)
  let L := shift (1 - Matrix.of P)
  have hR : R * R = R := by
    unfold R
    rw [← map_mul]
    congr 1
    ext i j
    simp [Matrix.mul_apply, ← Finset.sum_mul, hv]
  have hL : L * R = (X : ℝ[X]) • R := by
    have e : (1 - Matrix.of P) * replicateRow V v = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      ext i j
      simp [Matrix.mul_apply, ← Finset.sum_mul, hp.2]
    unfold L shift R
    rw [Matrix.add_mul, ← map_mul, e, map_zero, zero_add, Matrix.smul_mul, Matrix.one_mul]
  have e : shift (pinned P v) = L + R := by
    unfold pinned L R shift
    rw [map_add, add_right_comm]
  have eq : (L + R) * (1 + (X - 1 : ℝ[X]) • R) = L * (1 + (X : ℝ[X]) • R) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, hR, hL,
        Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hL, sub_smul, one_smul, smul_add]
    abel
  have hd := congrArg Matrix.det eq
  rw [Matrix.det_mul, Matrix.det_mul, det_reset hv, det_reset hv,
      show (1 + (X - 1) : ℝ[X]) = X by ring] at hd
  rw [e, ← det_shift]
  exact hd

theorem pinned_det (hp : Law P) (hv : ∑ i, v i = 1) :
    (pinned P v).det = oneMass P := by
  have h := shift_pinned hp hv
  have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) h
  simp [mul_add] at h0
  have h1 := congrArg (fun p : ℝ[X] => p.coeff 1) h
  rw [one_mass_coeff hp]
  simpa [mul_add, coeff_mul_X, shift_zero, ← h0] using h1

theorem constant_trace (hp : Law P) (hv : ∑ i, v i = 1) (hm : 0 < oneMass P) :
    constant P = (pinned P v)⁻¹.trace - 1 := by
  have ha : IsUnit (pinned P v).det := by rw [pinned_det hp hv]; exact hm.ne'.isUnit
  have h := congrArg (fun p : ℝ[X] => p.coeff 2) (shift_pinned hp hv)
  change ((shift (pinned P v)).det * X).coeff 2 = (forestPoly P * (1 + X)).coeff 2 at h
  rw [mul_add, mul_one, coeff_add, coeff_mul_X _ 1, coeff_mul_X _ 1, shift_one _ ha,
      pinned_det hp hv, ← one_mass_coeff hp] at h
  rw [constant, ← one_mass_coeff hp, div_eq_iff hm.ne']
  linarith

end Kemeny
