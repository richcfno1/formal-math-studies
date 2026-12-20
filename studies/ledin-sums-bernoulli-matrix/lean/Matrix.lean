import Reconstruct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Ledin
noncomputable section
open Finset Polynomial
variable {m n j r : ℕ} {p q : ℚ[X]}

def table (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of (fun i j => B i.val j.val)
def result (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of (fun i j => (I i.val).coeff j.val)

theorem upper (h : m<j) : B m j = 0 := by
  cases m with
  | zero => rw [B,ite_eq_right (by omega)]
  | succ m =>
    rw [B,b,ite_eq_right (by omega),Ico_eq_empty_of_le (by omega),sum_empty]

theorem product (n : ℕ) : table n * result n = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  change (∑ r : Fin n, B i.val r.val * (I r.val).coeff j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun r => B i.val r * (I r).coeff j.val)]
  have e : (∑ r ∈ range (i.val+1), B i.val r * (I r).coeff j.val) =
      ∑ r ∈ range n, B i.val r * (I r).coeff j.val := by
    apply sum_subset (range_mono i.isLt)
    intro r _ h
    rw [mem_range] at h
    rw [upper (by omega : i.val<r),zero_mul]
  have t := congrArg (fun p : ℚ[X] => p.coeff j.val) (bary i.val)
  simp only [finsetSum_coeff,smul_eq_C_mul,coeff_C_mul,coeff_X_pow] at t
  rw [←e,t]
  simp [Fin.ext_iff,eq_comm]

theorem matrix_inverse (n : ℕ) : (table n)⁻¹ = result n := Matrix.inv_eq_right_inv (product n)

theorem left_product (n : ℕ) : result n * table n = 1 := mul_eq_one_comm.mp (product n)

end
end Ledin
