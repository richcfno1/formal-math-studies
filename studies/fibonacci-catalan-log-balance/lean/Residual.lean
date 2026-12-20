import Window

namespace CF
noncomputable section

def v (x t : ℝ) := 8*t+4-x

def R (x : ℝ) (n : ℕ) :=
  v x n*(x+4)*B x n - (v x n+12)*B x (n+1)

theorem residual_rec (x : ℝ) (n : ℕ) :
    ((n:ℝ)+3)*(v x n)*R x (n+1) =
    (v x n+20)*x*((n:ℝ)+1)*R x n + 30*x*(x+4)*B x (n+1) := by
  unfold R v
  push_cast
  linear_combination -(8*(n:ℝ)+4-x)*(8*n+24-x)*B_rec x n

theorem coefficient {x t : ℝ} (hx : ShiftRange x) (ht : 4 ≤ t) :
    200*(v x t+20)*x*(t+1)^3 + 30*x*(x+4)*(t+1)^2*t^2 ≤
    800*(t+3)*v x t*t^2 := by
  obtain ⟨l,h⟩ := hx
  have xt : 0 < x := by linarith
  have tt : 0 < t := by linarith
  have vp : 8*t ≤ v x t := by unfold v; linarith
  have vv : 0 < v x t := by linarith
  have cp : v x t+20 ≤ 8*(t+3) := by unfold v; linarith
  have c : t+1 ≤ 5/4*t := by linarith
  have d : 30*x*(x+4) ≤ 300 := by nlinarith
  calc
    _ ≤ 200*(8*(t+3))*(5/3)*(5/4*t)^3 + 300*(5/4*t)^2*t^2 := by gcongr
    _ ≤ 800*(t+3)*(8*t)*t^2 := by
      nlinarith [show 0 < t^4 by positivity,show 0 < t^3 by positivity]
    _ ≤ _ := by gcongr

theorem fourfold {x : ℝ} (hx : ShiftRange x) (n : ℕ) (hn : 5 ≤ n) :
    4*B x n ≤ B x (n+1) := by
  have b := barriers hx n (by omega)
  have bp := b.pos
  have h : (5:ℝ) ≤ n := by exact_mod_cast hn
  have r : 0 ≤ 2*(n:ℝ)*(x+4)-4*(2*n+3) := by
    nlinarith [mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg (α:=ℝ) n)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*n+3 by positivity)
  linear_combination b.lo + B x n*r

theorem residual {x : ℝ} (hx : ShiftRange x) (n : ℕ) (hn : 4 ≤ n) :
    0 ≤ R x n ∧ (n:ℝ)^2 * R x n ≤ 200 * B x (n+1) := by
  have xt : 0 < x := by linarith [hx.1]
  induction n,hn using Nat.le_induction with
  | base =>
    unfold R v
    rw [B_four,B_five]
    push_cast
    have d := mul_le_mul_of_nonneg_right hx.2 (show 0 ≤ x^4 by positivity)
    constructor <;> nlinarith [show 0 ≤ x^3 by positivity, show 0 ≤ x^4 by positivity,
      show 0 ≤ x^5 by positivity]
  | succ n h ih =>
    have nt : (4:ℝ) ≤ n := by exact_mod_cast h
    have tn : (0:ℝ) < n := by linarith
    have vp : 0 < v x n := by unfold v; linarith [hx.2]
    have bp := (barriers hx (n+1) (by omega)).pos
    have r := ih.1
    constructor
    · apply nonneg_of_mul_nonneg_right _ (show 0 < ((n:ℝ)+3)*v x n by positivity)
      rw [residual_rec]
      positivity
    · push_cast
      have ff := fourfold hx (n+1) (by omega)
      have d := coefficient hx nt
      apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+3)*v x n*n^2 by positivity)
      linear_combination (n:ℝ)^2*((n:ℝ)+1)^2*residual_rec x n +
        (v x n+20)*x*((n:ℝ)+1)^3*ih.2 + B x (n+1)*d +
        200*((n:ℝ)+3)*v x n*n^2*ff

end
end CF
