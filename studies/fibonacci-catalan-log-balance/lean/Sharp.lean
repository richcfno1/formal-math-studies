import Residual

namespace CF
noncomputable section

theorem twice {x : ℝ} (hx : ShiftRange x) (n : ℕ) (hn : 4 ≤ n) :
    B x n * B x (n+2) ≤ 2*B x (n+1)^2 := by
  have t : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have nt : 0 < (n:ℝ) := by linarith
  have r : 0 ≤ 2*(n:ℝ)*(2*n+6)-9 := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ)*(2*n+6) by positivity)
  linear_combination (raw_window hx n hn).2 + B x (n+1)^2*r

def Δ (x : ℝ) (n : ℕ) :=
  v x n*(v x n+20)*(B x n*B x (n+2)-B x (n+1)^2) - 96*B x (n+1)^2

theorem Δ_eq (x : ℝ) (n : ℕ) :
    Δ x n = (v x n+8)*R x n*B x (n+1) - v x n*R x (n+1)*B x n := by
  unfold Δ R v
  push_cast
  ring

theorem Δ_bound {x : ℝ} (hx : ShiftRange x) (n : ℕ) (hn : 4 ≤ n) :
    -3600*(n:ℝ)*B x (n+1)^2 ≤ (n:ℝ)^2*Δ x n ∧
     (n:ℝ)^2*Δ x n ≤ 2200*(n:ℝ)*B x (n+1)^2 := by
  have t : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have bp := (barriers hx n hn).pos
  have bq := (barriers hx (n+1) (by omega)).pos
  have hv : 0 < v x n := by unfold v; linarith [hx.2]
  have vp : 0 ≤ 9*(n:ℝ) - v x n := by unfold v; linarith [hx.1]
  have vq : 0 ≤ 11*(n:ℝ) - (v x n+8) := by unfold v; linarith [hx.1]
  obtain ⟨r,s⟩ := residual hx n hn
  obtain ⟨u,w⟩ := residual hx (n+1) (by omega)
  push_cast at w
  have w' : (n:ℝ)^2 * R x (n+1) ≤ 200*B x (n+2) := by
    exact le_trans (by gcongr; linarith) w
  rw [Δ_eq]
  constructor
  · linear_combination v x n*B x n*w' + 200*v x n*twice hx n hn +
      400*B x (n+1)^2*vp + (n:ℝ)^2*(v x n+8)*B x (n+1)*r
  · linear_combination (v x n+8)*B x (n+1)*s + 200*B x (n+1)^2*vq +
      (n:ℝ)^2*v x n*B x n*u

def ErrorBand (K t P Q : ℝ) := |t^3*(Q-P)-3/2*t*P| ≤ K*P

theorem sharp_shift {x : ℝ} (hx : ShiftRange x) (n : ℕ) (hn : 4 ≤ n) :
    ErrorBand 80 n (B x (n+1)^2) (B x n*B x (n+2)) := by
  have t : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have nt : 0 < (n:ℝ) := by linarith
  have hv : 0 < v x n := by unfold v; linarith [hx.2]
  have d : 64*(n:ℝ)^2 ≤ v x n*(v x n+20) := by
    have l : 8*(n:ℝ) ≤ v x n := by unfold v; linarith [hx.2]
    nlinarith [mul_self_le_mul_self (show 0 ≤ 8*(n:ℝ) by positivity) l]
  have e : v x n*(v x n+20) ≤ 64*(n:ℝ)^2+248*n := by
    have u : v x n ≤ 8*(n:ℝ)+4 := by unfold v; linarith [hx.1]
    nlinarith [mul_self_le_mul_self hv.le u]
  obtain ⟨l,r⟩ := Δ_bound hx n hn
  unfold Δ at l r
  unfold ErrorBand
  apply abs_le.mpr
  constructor
  · have m : 0 ≤ 80*(v x n*(v x n+20))-3/2*n*(v x n*(v x n+20)-64*n^2)-3600*n^2 := by
      nlinarith [mul_le_mul_of_nonneg_left e nt.le]
    apply le_of_mul_le_mul_left _ (show 0 < v x n*(v x n+20) by positivity)
    linear_combination (n:ℝ)*l + B x (n+1)^2*m
  · have m : 0 ≤ 80*(v x n*(v x n+20))+3/2*n*(v x n*(v x n+20)-64*n^2)-2200*n^2 := by
      nlinarith [mul_le_mul_of_nonneg_left d nt.le]
    apply le_of_mul_le_mul_left _ (show 0 < v x n*(v x n+20) by positivity)
    linear_combination (n:ℝ)*r + B x (n+1)^2*m

end
end CF
