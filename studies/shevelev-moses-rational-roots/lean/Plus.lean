import Center

namespace Shevelev
noncomputable section


theorem dpos (x : ℚ) (m : ℕ) (h : (m:ℚ) ≤ x) : 0 ≤ D x m := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    rw [D]
    push_cast at h
    exact mul_nonneg (ih (by linarith)) (by linarith)

theorem grow (x : ℚ) (h : 0 < x) (m : ℕ) :
    |D x (m+1)| < T x (m+1) := by
  induction m with
  | zero =>
    rw [nextT,startT,D,D,D]
    push_cast
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  | succ m ih =>
    rw [nextT,D.eq_2 x (m+1),abs_mul]
    push_cast
    have t : (x+(m+1+1))*|D x (m+1)| < (x+(m+1+1))*T x (m+1) :=
      mul_lt_mul_of_pos_left ih (by positivity)
    rcases le_or_gt 0 (D x (m+1)) with u|u
    · have b : |x-((m:ℚ)+1)-1| ≤ x+(m+1+1) := by
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      have v := mul_le_mul_of_nonneg_left b (abs_nonneg (D x (m+1)))
      linarith [mul_nonneg h.le u]
    have l : x < m+1 := by
      by_contra! f
      have z := dpos x (m+1) (by push_cast; exact f)
      linarith
    rw [abs_of_neg u,abs_of_neg (by linarith : x-((m:ℚ)+1)-1<0)]
    rw [abs_of_neg u] at t
    linarith

theorem positive (x : ℚ) (h : 0 < x) (m : ℕ) :
    0 < T x m ∧ 0 < S x x (m+1) := by
  cases m with
  | zero => simp [S,D]
  | succ m =>
    have t := grow x h m
    have v := (abs_lt.mp t).1
    constructor
    · exact lt_of_le_of_lt (abs_nonneg _) t
    linarith [twice x (m+1)]

theorem T_zero (m : ℕ) : T (0:ℚ) m = ↑(m.factorial) := by
  induction m with
  | zero => simp
  | succ m ih => rw [nextT,ih,Nat.factorial_succ]; push_cast; ring

theorem D_zero (m : ℕ) : D (0:ℚ) m = (-1:ℚ)^m * m.factorial := by
  induction m with
  | zero => simp [D]
  | succ m ih => rw [D,ih,Nat.factorial_succ,pow_succ]; push_cast; ring

theorem S_zero (m : ℕ) : S (0:ℚ) 0 (m+1)=0 ↔ Odd m := by
  have t := twice (0:ℚ) m
  rw [D_zero,T_zero] at t
  have p : (0:ℚ)< m.factorial := by positivity
  rcases Nat.even_or_odd m with h|h
  · rw [h.neg_one_pow] at t
    exact iff_of_false (by intro u; linarith) (Nat.not_odd_iff_even.mpr h)
  rw [h.neg_one_pow] at t
  exact iff_of_true (by linarith) h

end
end Shevelev
