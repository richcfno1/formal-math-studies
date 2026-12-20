import Counting

namespace Quadrant
noncomputable section
open Polynomial Finset
variable {i j n l s : ℕ} {r : Bool}

abbrev N (s : ℕ) := Q false 0 s

theorem base_zero : N 0 = 1 := by rw [N,tiny (by decide),catalan_zero,Nat.cast_one]

theorem base_one : N 1 = 1 := by rw [N,tiny (by decide),catalan_one,Nat.cast_one]

theorem base_split (s : ℕ) :
    N (s+2) = (∑ i ∈ range s, X * (N (i+1)*N (s-i))) +
      X * N (s+1) + N (s+1) := by
  rw [N,recursion,sum_range_succ',sum_range_succ]
  have z : Q false 0 0 = 1 := base_zero
  simp [term,z,N]

theorem base_cap (s : ℕ) : (N (s+1)).natDegree ≤ s := by
  simpa using cap false 0 (s+1)

theorem base_high (s : ℕ) : (N (s+1)).coeff s = 1 := by
  induction s with
  | zero => rw [base_one]; simp
  | succ s h =>
    rw [base_split,coeff_add,coeff_add,coeff_X_mul,h,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (base_cap s)),finsetSum_coeff]
    have g : ∀ i ∈ range s, (X*(N (i+1)*N (s-i))).coeff (s+1) = 0 := by
      intro i hi
      rw [coeff_X_mul]
      apply coeff_eq_zero_of_natDegree_lt
      refine lt_of_le_of_lt natDegree_mul_le ?_
      have d := cap false 0 (s-i)
      have := base_cap i
      simp only [N,Bool.toNat_false,mem_range] at *
      omega
    rw [sum_eq_zero g]
    simp

theorem base_next (s : ℕ) : (N (s+2)).coeff s = (s+2).choose 2 := by
  induction s with
  | zero => rw [base_split,base_one]; simp
  | succ s ih =>
    rw [base_split,coeff_add,coeff_add,coeff_X_mul,ih,base_high,finsetSum_coeff]
    have g (i : ℕ) (hi : i ∈ range (s+1)) :
        (X*(N (i+1)*N (s+1-i))).coeff (s+1) = 1 := by
      rw [coeff_X_mul]
      have eq (n : ℕ) := natDegree_eq_of_le_of_coeff_ne_zero (base_cap n)
        (by rw [base_high]; decide)
      have e := coeff_mul_degree_add_degree (N (i+1)) (N (s-i+1))
      rw [leadingCoeff,leadingCoeff,eq,eq,base_high,base_high,mul_one] at e
      simp only [mem_range] at hi
      rw [show i+(s-i) = s by omega] at e
      rw [show s+1-i=s-i+1 by omega,e]
    rw [sum_congr rfl g,sum_const,card_range,smul_eq_mul,mul_one,
      Nat.choose_succ_succ (s+2) 1,Nat.choose_one_right]
    change s+1+(s+2).choose 2+1 = s+2+(s+2).choose 2
    omega

end
end Quadrant
