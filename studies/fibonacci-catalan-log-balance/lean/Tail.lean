import Barriers

namespace CF
noncomputable section
def SmallRange (y : ℝ) := -1 ≤ y ∧ y ≤ -(1/2)

theorem shift_growth {x : ℝ} (hx : ShiftRange x) (n : ℕ) (hn : 4 ≤ n) :
    (11/2 : ℝ)^n ≤ (n:ℝ)^2 * B x n := by
  obtain ⟨lo,hi⟩ := hx
  have xt : 0 < x := by linarith
  induction n,hn using Nat.le_induction with
  | base =>
    rw [B_four]
    push_cast
    nlinarith [show (3/2:ℝ)^3 ≤ x^3 by gcongr,show (3/2:ℝ)^4 ≤ x^4 by gcongr]
  | succ n h ih =>
    have nt : (4:ℝ) ≤ n := by exact_mod_cast h
    have b := barriers ⟨lo,hi⟩ n h
    have bp := b.pos
    push_cast
    rw [pow_succ]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*n+3 by positivity)
    have res : 0 ≤ ((n:ℝ)+2) * n * (11/2) * B x n := by positivity
    linear_combination (2*(n:ℝ)+3)*(11/2)*ih + ((n:ℝ)+1)^2*b.lo +
      2*n*((n:ℝ)+1)^2*B x n*lo + res

theorem small_growth {y : ℝ} (hy : SmallRange y) (n : ℕ) :
    0 ≤ B y n ∧ B y n ≤ (7/2 : ℝ)^n := by
  obtain ⟨lo,hi⟩ := hy
  induction n using Nat.twoStepInduction with
  | zero => rw [B_zero]; norm_num
  | one => rw [B_one]; constructor <;> norm_num <;> linarith
  | more n h k =>
    have bp := h.1
    have bq := k.1
    have l : 0 ≤ (2*y+4)*((n:ℝ)+1)+2*y+2 := by
      nlinarith [mul_nonneg (show 0 ≤ 2*y+4 by linarith) (Nat.cast_nonneg (α:=ℝ) n)]
    have r : 0 ≤ -(y*(y+4)*((n:ℝ)+1)) := by
      rw [← neg_mul,← neg_mul]
      have : 0 ≤ -y := by linarith
      have : 0 ≤ y+4 := by linarith
      positivity
    constructor
    · apply nonneg_of_mul_nonneg_right _ (show 0 < (n:ℝ)+3 by positivity)
      rw [B_rec,sub_eq_add_neg,← neg_mul]
      exact add_nonneg (mul_nonneg l bq) (mul_nonneg r bp)
    · apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+3 by positivity)
      rw [B_rec,pow_succ,pow_succ]
      have res : 0 ≤ ((n:ℝ)+1)*(-(y+1/2))*(7/2-y)+(35/2-7*y) := by
        have : 0 ≤ -(y+1/2) := by linarith
        have : 0 ≤ 7/2-y := by linarith
        have : 0 ≤ 35/2-7*y := by linarith
        positivity
      have k' := k.2
      rw [pow_succ] at k'
      linear_combination ((2*y+4)*((n:ℝ)+1)+2*y+2)*k' +
        (-(y*(y+4)*((n:ℝ)+1)))*h.2 + (7/2)^n*res

theorem suppress (n : ℕ) (hn : 36 ≤ n) :
    5 * (n:ℝ)^4 * (7/2 : ℝ)^n ≤ (11/2 : ℝ)^n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    have nt : (36:ℝ) ≤ n := by exact_mod_cast h
    have k : (n:ℝ)+1 ≤ 11/10*(n:ℝ) := by linarith
    push_cast
    rw [pow_succ _ n,pow_succ _ n]
    calc
      _ ≤ 5 * (11/10*(n:ℝ))^4 * ((7/2)^n * (7/2)) := by gcongr
      _ = (5 * (n:ℝ)^4 * (7/2)^n) * ((11/10)^4*(7/2)) := by ring
      _ ≤ _ := mul_le_mul ih (by norm_num) (by positivity) (by positivity)

theorem remainder {x y : ℝ} (hx : ShiftRange x) (hy : SmallRange y)
    (m n : ℕ) (hm : 36 ≤ m) (hn : m ≤ n) :
    0 ≤ B y n ∧ 5*(m:ℝ)^2*B y n ≤ B x n := by
  have nn : 36 ≤ n := le_trans hm hn
  have nt : 36 ≤ (n:ℝ) := by exact_mod_cast nn
  have gn := small_growth hy n
  have bp := gn.1
  refine ⟨bp,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 from pow_pos (by linarith) _)
  calc
    _ ≤ (n:ℝ)^2*(5*n^2*(7/2:ℝ)^n) := by gcongr; exact gn.2
    _ = 5 * (n:ℝ)^4 * (7/2:ℝ)^n := by ring
    _ ≤ _ := le_trans (suppress n nn) (shift_growth hx n (by omega))

end
end CF
