import Roots

namespace GraphBell
noncomputable section

def C (z : ℝ) : Fin 8 → ℝ
  | 7 => 1
  | 6 => z-1
  | 5 => z^2-z-2
  | 4 => z^3-z^2-2*z-1
  | 3 => z^4-z^3-2*z^2-z-5
  | 2 => z^5-z^4-2*z^3-z^2-5*z-5
  | 1 => z^6-z^5-2*z^4-z^3-5*z^2-5*z
  | 0 => z^7-z^6-2*z^5-z^4-5*z^3-5*z^2+3

def F (z : ℝ) (b : ℕ → ℝ) (n : ℕ) := ∑ i : Fin 8, C z i * b (n+i.val)

theorem stepFilter {z : ℝ} (h : P z = 0) (n : ℕ) :
    F z a (n+1) = z * F z a n := by
  unfold P at h
  simp [F,Fin.sum_univ_succ,C,Nat.add_assoc]
  linear_combination recurrence n - a n * h

theorem initialFilter (z : ℝ) : F z a 0 = z^5*(z^2-1) := by
  simp [F,Fin.sum_univ_succ,C,init0,init1,init2,init3,init4,init5,init6,init7]
  ring

theorem exactFilter {z : ℝ} (h : P z = 0) (n : ℕ) :
    F z a n = z ^ n * (z^5 * (z^2-1)) := by
  induction n with
  | zero => rw [initialFilter,pow_zero,one_mul]
  | succ n ih => rw [stepFilter h,ih,pow_succ]; ring

theorem largeInitial {z : ℝ} (hz : rate ≤ |z|) : 9/10 ≤ |z^5*(z^2-1)| := by
  have hl : rate^2 ≤ |z|^2 := pow_le_pow_left₀ (by norm_num [rate]) hz 2
  rw [sq_abs] at hl
  rw [abs_mul,abs_pow]
  have h' : rate^2-1 ≤ |z^2-1| := le_trans (by linarith) (le_abs_self _)
  calc
    _ ≤ rate^5 * (rate^2-1) := by norm_num [rate]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num [rate]) hz 5) h'
      (by norm_num [rate]) (by positivity)

theorem grows {z : ℝ} (h : P z = 0) (hz : rate ≤ |z|) (n : ℕ) :
    rate^n * (9/10) ≤ |F z a n| := by
  rw [exactFilter h,abs_mul,abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num [rate]) hz n)
    (largeInitial hz) (by norm_num) (by positivity)
end
end GraphBell
