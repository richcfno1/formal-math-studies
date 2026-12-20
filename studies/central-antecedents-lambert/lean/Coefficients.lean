import Catalan

noncomputable section
namespace Barry
open PowerSeries

theorem binomial_coeff (k n : ℕ) :
    coeff n ((1+X)^k:Series) = (k.choose n : ℚ) := by
  rw [add_comm,add_pow,map_sum]
  simp only [one_pow,mul_one,coeff_mul_natCast,coeff_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · intro h
    rw [Finset.mem_range,not_lt] at h
    simp [Nat.choose_eq_zero_of_lt (show k < n by omega)]

def ballot (k n : ℕ) : ℚ :=
  k.choose n - if n = 0 then 0 else (k.choose (n-1) : ℚ)

theorem ballot_coeff (k n : ℕ) :
    coeff n ((1-X)*(1+X)^k:Series) = ballot k n := by
  rw [sub_mul,one_mul,map_sub,binomial_coeff,ballot]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n => rw [coeff_succ_X_mul,binomial_coeff];simp

theorem ballot_identity (k n : ℕ) :
    (k-n+1:ℚ)*ballot k n = (k-2*(n:ℚ)+1)*(k.choose n : ℚ) := by
  rw [ballot]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.cast_succ]
    by_cases h : n ≤ k
    · have hch := congrArg Nat.cast (Nat.choose_succ_right_eq k n) (α:=ℕ) (β:=ℚ)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] at hch
      linear_combination hch
    · rw [Nat.choose_eq_zero_of_lt (show k<n by omega),
        Nat.choose_eq_zero_of_lt (show k<n+1 by omega)]
      simp

theorem printed_identity (m n : ℕ) :
    (((m:ℚ)-1)*n+1)*coeff n (g m) = (((m:ℚ)-2)*n+1)*((m*n).choose n : ℚ) := by
  rw [catalan_diagonal,ballot_coeff]
  have h := ballot_identity (m*n) n
  rw [Nat.cast_mul] at h
  linear_combination h

theorem exceptional (m n : ℕ) :
    ((m:ℚ)-1)*n+1 = 0 ↔ m = 0 ∧ n = 1 := by
  cases m with
  | zero => simp [neg_mul];constructor <;> intro h
            · exact_mod_cast (show (n:ℚ)=1 by linarith)
            · rw [h];norm_num
  | succ m => simp only [Nat.cast_succ,add_sub_cancel_right,Nat.succ_ne_zero,false_and,
      iff_false];positivity

theorem printed_formula (m n : ℕ) (h : ¬(m = 0 ∧ n = 1)) :
    coeff n (g m) =
      (((m:ℚ)-2)*n+1)/(((m:ℚ)-1)*n+1)*((m*n).choose n : ℚ) := by
  rw [div_mul_eq_mul_div,eq_div_iff (mt (exceptional m n).mp h),mul_comm]
  exact printed_identity m n

theorem zero_row (n : ℕ) :
    coeff n (g 0) = if n = 0 then 1 else if n = 1 then -1 else 0 := by
  rw [catalan_diagonal,zero_mul,pow_zero,mul_one,map_sub,coeff_one,coeff_X]
  split_ifs <;> norm_num
  omega

theorem one_row (n : ℕ) : coeff n (g 1) = 1 - (n:ℚ) := by
  rw [printed_formula _ _ (by simp),one_mul,Nat.choose_self];push_cast;ring

end Barry
