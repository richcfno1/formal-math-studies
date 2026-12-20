import Blocks
import Chebyshev
open Finset Polynomial
noncomputable section
namespace Jacob

open Matrix

def F : ℕ → Func
  | 0 => lcoeff ℚ 0
  | 1 => lcoeff ℚ 1
  | 2 => lcoeff ℚ 2
  | 3 => leval 3
  | 4 => nu
  | i+5 => tail i

def test (B : ℕ → ℚ[X]) : Table := fun i j => F i (B j)
def raw : Table := fun i j => F i (X^j)
def coords (B : ℕ → ℚ[X]) : Table := fun i j => (B j).coeff i

theorem columns (B : ℕ → ℚ[X]) (h : ∀ j, (B j).natDegree ≤ j) (n : ℕ) :
    (box n (test B)).det = (box n raw).det * ∏ i : Fin n, (B i.val).coeff i.val := by
  have eq : box n (test B) = box n raw * box n (coords B) := by
    ext i j
    have e : B j.val = ∑ k : Fin n, C ((B j.val).coeff k.val)*X^k.val := by
      rw [Fin.sum_univ_eq_sum_range (fun k => C ((B j.val).coeff k)*X^k)]
      exact as_sum_range_C_mul_X_pow' _ ((h j.val).trans_lt j.isLt)
    simp only [box,Matrix.mul_apply,of_apply,raw,test,coords]
    conv => lhs;rw [e,map_sum]
    exact sum_congr rfl fun k _ => (cscale _ _ _).trans (mul_comm _ _)
  have tri : (box n (coords B)).IsUpperTriangular := fun i j hij =>
    coeff_eq_zero_of_natDegree_lt ((h j.val).trans_lt hij)
  rw [eq,det_mul,det_of_isUpperTriangular tri]
  rfl

theorem chebDet (n : ℕ) : (box (n+1) (test P)).det = (box (n+1) raw).det * 2 := by
  rw [columns P bound,Fin.prod_univ_succ]
  simp only [Fin.val_succ,top,prod_const_one,Fin.val_zero,mul_one]
  rw [P,coeff_C_zero]

def B (i : ℕ) : ℚ[X] := if i<4 then X^i else X^(i-4)*W

theorem atHigh (i : ℕ) : B (4+i) = X^i*W := by simp [B]

theorem basic (i : ℕ) : (B i).natDegree ≤ i ∧ (B i).coeff i = 1 := by
  by_cases hi : i<4
  · simp [B,hi]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
  rw [atHigh,wmul]
  constructor
  · apply (natDegree_sub_le_of_le (natDegree_X_pow_le _) ((natDegree_C_mul_le _ _).trans
        (natDegree_X_pow_le _))).trans
    omega
  · simp [coeff_X_pow,show 4+j=j+4 by omega]

theorem basisDet (n : ℕ) : (box n (test B)).det = (box n raw).det := by
  rw [columns B (fun j => (basic j).1)]
  simp [(basic _).2]

end Jacob
