import Rows
open Finset Polynomial
noncomputable section
namespace Barry
variable {R : Type*} [CommRing R]

variable (c : ℕ → R) (A B : R)

theorem degreeL : (L A B).natDegree ≤ 1 := by
  unfold L
  exact (natDegree_sub_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X_le))

theorem degreeXC (a : R) : (X + C a).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le natDegree_X_le (by simp)

theorem degreeP : ∀ n : ℕ, (P c A B n).natDegree ≤ n
  | 0 => by simp [P]
  | 1 => degreeXC _
  | n+2 => by
    rw [P]
    exact (natDegree_sub_le_of_le
      (natDegree_mul_le_of_le (degreeXC _) (degreeP (n+1)))
      (natDegree_mul_le_of_le (degreeL _ _) (degreeP n))).trans (by omega)

theorem degreeQ : ∀ n : ℕ, (Q c A B n).natDegree ≤ n
  | 0 => by simp [Q]
  | n+1 => natDegree_add_le_of_degree_le (degreeP c A B _)
      ((natDegree_C_mul_le _ _).trans ((degreeP c A B n).trans (by omega)))

theorem degreeT {n j : ℕ} (h : j ≤ n) : (T c A B n j).natDegree ≤ n := by
  apply (natDegree_mul_le_of_le (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (degreeL A B))) (degreeP c A B j)).trans
  simp [Nat.sub_add_cancel h]

theorem topP : ∀ n : ℕ, (P c A B n).coeff n = 1
  | 0 => by simp [P]
  | 1 => by simp [P]
  | n+2 => by
    rw [P,coeff_sub,coeff_eq_zero_of_natDegree_lt
      ((natDegree_mul_le_of_le (degreeL _ _) (degreeP c A B n)).trans_lt (by omega)),
      sub_zero,add_mul,coeff_add,coeff_X_mul,topP (n+1),coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((degreeP c A B (n+1)).trans_lt (by omega)),mul_zero,add_zero]

theorem topQ : ∀ n : ℕ, (Q c A B n).coeff n = 1
  | 0 => by simp [Q]
  | n+1 => by
    rw [Q,coeff_add,topP,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
      ((degreeP c A B n).trans_lt (by omega)),mul_zero,add_zero]

theorem Tsucc {n j : ℕ} (h : j ≤ n) :
    T c A B (n+1) j = L A B * T c A B n j := by
  simp only [T, show n+1-j=n-j+1 by omega, pow_succ',mul_assoc]

end Barry
