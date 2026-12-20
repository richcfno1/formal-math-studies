import Masks

open Finset
namespace Zigzag
noncomputable section

theorem binomial_step (m k : ℕ) :
    ((m.choose (k+1) : ℕ) : ℝ) * (m+1) * (k+1) =
      ((m+1).choose k) * ((m:ℝ)+1-k) * (m-k) := by
  by_cases h : k ≤ m
  · have H : m.choose (k+1) * (m+1) * (k+1) =
        (m+1).choose k * (m+1-k) * (m-k) := by
      rw [mul_right_comm, Nat.choose_succ_right_eq,
        mul_right_comm, Nat.choose_mul_succ_eq]
    have H' := congrArg Nat.cast (α := ℕ) (β := ℝ) H
    simp only [Nat.cast_mul, Nat.cast_sub h, Nat.cast_sub (show k ≤ m+1 by omega),
      Nat.cast_add,Nat.cast_one] at H'
    exact H'
  · rw [Nat.choose_eq_zero_of_lt (show m < k+1 by omega)]
    rcases eq_or_lt_of_le (show m+1 ≤ k by omega) with he|he
    · subst k
      simp
    · rw [Nat.choose_eq_zero_of_lt he]
      simp

theorem C_step (m : ℕ) (k : ℤ) :
    C m k * (m+1) * k = C (m+1) (k-1) * ((m:ℝ)-k+2) * (m-k+1) := by
  by_cases hk : k ≤ 0
  · by_cases he : k = 0
    · simp [he,C]
    · simp [C,show ¬0 ≤ k by omega,show ¬1 ≤ k by omega]
  obtain ⟨j,hj⟩ : ∃ j : ℕ, k = ↑j + 1 := ⟨(k-1).toNat,by omega⟩
  have h := binomial_step m j
  rw [hj]
  simp only [C,ite_eq_left (show (0:ℤ) ≤ ↑j + 1 by omega),add_sub_cancel_right,
    ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast,
    show ((j:ℤ)+1).toNat = j+1 by omega,Int.cast_add,Int.cast_natCast,Int.cast_one]
  rw [h]
  ring

theorem X_step (n i : ℕ) : X n (i+2) = X n i - 1 := by
  unfold X
  omega

theorem Y_step (n i : ℕ) : Y n (i+2) = Y n i - 1 := by
  unfold Y
  omega

theorem W_form {n i : ℕ} (hn : 5 ≤ n) (h : n%2 = i%2) :
    W n i = 2 * (C (a i) (X n i) * C (b i) (Y n i)) := by
  by_cases hi : 0 < i
  · exact W_count h hi
  rw [W_small (by omega)]
  have hx : 0 < X n i := by unfold X; omega
  have hz : a i < (X n i).toNat := by unfold a; omega
  simp [C,hx.le,Nat.choose_eq_zero_of_lt hz]

end
end Zigzag
