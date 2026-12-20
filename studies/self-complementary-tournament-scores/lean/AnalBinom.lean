import Target

namespace Score
open Finset

def moment (n : ℕ) : ℕ := ∑ i ∈ range (n+1), i * B i * B (n-i)

theorem twice_moment (n : ℕ) : 2 * moment n = n * conv B B n := by
  have hs : moment n = ∑ i ∈ range (n+1), (n-i) * B (n-i) * B i := by
    unfold moment
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [show n+1-1=n by omega,show n-(n-i)=i by omega]
  rw [two_mul,hs]
  nth_rw 1 [← hs]
  rw [moment,← sum_add_distrib,conv,mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  calc
    _ = (i + (n-i)) * (B i * B (n-i)) := by ring
    _ = _ := by rw [show i+(n-i)=n by omega]

theorem moment_succ (n : ℕ) : moment (n+1) = 4 * moment n + 2 * conv B B n := by
  rw [moment,sum_range_succ',moment,conv,mul_sum,mul_sum,← sum_add_distrib,zero_mul,zero_mul,
    add_zero]
  apply sum_congr rfl
  intro i _
  unfold B
  rw [Nat.add_sub_add_right,Nat.succ_mul_centralBinom_succ]
  ring

theorem central_conv (n : ℕ) : conv B B n = 4^n := by
  induction n with
  | zero => simp [conv,B]
  | succ n ih =>
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n+1 by omega)
    rw [← twice_moment,moment_succ,ih,pow_succ]
    have e := twice_moment n
    rw [ih] at e
    nlinarith only [e]

theorem fourth_lo {a : ℕ → ℕ} (h : Estimates a) (n : ℕ) :
    4^n ≤ conv (conv a a) (conv a a) n := by
  rw [← central_conv]
  exact sum_le_sum fun i _ => Nat.mul_le_mul (h.lo i) (h.lo (n-i))

theorem fourth_hi {a : ℕ → ℕ} (h : Estimates a) (n : ℕ) :
    conv (conv a a) (conv a a) n ≤ 4^(n+4) := by
  rw [← central_conv]
  unfold conv
  rw [show n+4+1=2+(n+1+2) by omega,sum_range_add _ 2,sum_range_add _ (n+1)]
  refine (le_add_of_le_of_nonneg (show _ ≤ _ from ?_) (Nat.zero_le _)).trans (Nat.le_add_left _ _)
  apply sum_le_sum
  intro i hi
  have h' := mem_range.mp hi
  rw [show n+4-(2+i)=n-i+2 by omega,show 2+i=i+2 by omega]
  exact Nat.mul_le_mul (h.hi i) (h.hi (n-i))

end Score
