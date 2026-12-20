import Shift
namespace CF
noncomputable section

def ShiftRange (x : ℝ) := 3/2 ≤ x ∧ x ≤ 5/3

theorem B_four (x : ℝ) :
    B x 4 = x^4 + 4*x^3 + 12*x^2 + 20*x + 14 := by
  unfold B T C
  norm_num [Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
  ring

theorem B_five (x : ℝ) :
    B x 5 = x^5 + 5*x^4 + 20*x^3 + 50*x^2 + 70*x + 42 := by
  unfold B T C
  norm_num [Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
  ring

structure Barrier (x : ℝ) (n : ℕ) : Prop where
  pos : 0 < B x n
  lo : 2*(n:ℝ)*(x+4)*B x n ≤ (2*(n:ℝ)+3)*B x (n+1)
  hi : (2*(n:ℝ)+4)*B x (n+1) ≤ (2*(n:ℝ)+1)*(x+4)*B x n

theorem start {x : ℝ} (hx : ShiftRange x) : Barrier x 4 := by
  obtain ⟨lo,hi⟩ := hx
  have xt : 0 < x := by linarith
  have ht : 0 ≤ x-3/2 := by linarith
  have hc : x-3/2 ≤ 1/6 := by linarith
  constructor
  · rw [B_four]; positivity
  · rw [B_four,B_five]
    push_cast
    nlinarith [show (x-3/2)^2 ≤ 1/36 by nlinarith,
      show 0 ≤ (x-3/2)^3 by positivity, show 0 ≤ (x-3/2)^4 by positivity,
      show 0 ≤ (x-3/2)^5 by positivity]
  · rw [B_four,B_five]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ x^4 by positivity),
      show 0 ≤ x^3 by positivity, show 0 ≤ x^4 by positivity]

theorem step {x : ℝ} {n : ℕ} (hx : ShiftRange x) (hn : 4 ≤ n)
    (h : Barrier x n) : Barrier x (n+1) := by
  obtain ⟨lo,hi⟩ := hx
  have xt : 0 < x := by linarith
  have t : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have nt : 0 < (n:ℝ) := by linarith
  have bp := h.pos
  have bq : 0 < B x (n+1) := by
    have g : 0 < (2*(n:ℝ)+3)*B x (n+1) := lt_of_lt_of_le (by positivity) h.lo
    exact pos_of_mul_pos_right g (by positivity)
  constructor
  · exact bq
  · push_cast
    have residual : 0 ≤ 12*(n:ℝ) - 3*(n+5)*x := by
      nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ (n:ℝ)+5 by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+3)*(2*n) by positivity)
    linear_combination (2*(n:ℝ)+5)*x*(n+1)*h.lo +
      -((2*(n:ℝ)+5)*(2*n))*B_rec x n +
      (B x (n+1))*residual
  · push_cast
    apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+3)*(2*n+1) by positivity)
    have residual : 0 ≤ 3*((n:ℝ)+3)*x*B x (n+1) := by positivity
    linear_combination (2*(n:ℝ)+6)*x*(n+1)*h.hi +
      ((2*(n:ℝ)+6)*(2*n+1))*B_rec x n +
      residual

theorem barriers {x : ℝ} (hx : ShiftRange x) (n : ℕ) (hn : 4 ≤ n) : Barrier x n := by
  induction n,hn using Nat.le_induction with
  | base => exact start hx
  | succ n h ih => exact step hx h ih

end
end CF
