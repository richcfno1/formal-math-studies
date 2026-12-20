import Dynamics

namespace Sun
noncomputable section

def gain (t a : ℝ) := (t+a)/(t+2)
def gain2 (t a : ℝ) := (t+(a-1))*(t+a)/((t+1)*(t+2))

theorem drift {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    -D (F x) (n+2) = H (Y x) (U x (n+1)) (V x n) +
      J (Y x) (n+4)*gain n 4*D (U x) (n+1) -
      L (Y x) (n+4)*gain2 n 4*D (V x) n := by
  unfold D
  rw [normalized hx n, normalized hx (n+1)]
  push_cast
  rw [show (n:ℝ)+1+3 = n+4 by ring,show (n:ℝ)+2+1 = n+3 by ring,
      show (n:ℝ)+2+2 = n+4 by ring,show (n:ℝ)+1+1 = n+2 by ring,
      show (n:ℝ)+1+2 = n+3 by ring]
  unfold H J L gain gain2
  field_simp
  ring

set_option maxHeartbeats 1600000 in
theorem bend {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    -E (F x) (n+2) = 2*H (Y x) (U x (n+1)) (V x n) +
      J (Y x) (n+5)*gain n 5*E (U x) (n+1) -
      L (Y x) (n+5)*gain2 n 5*E (V x) n -
      2*B (Y x)/((n:ℝ)+2)*D (U x) (n+1) +
      4*(Y x)^3*((n:ℝ)+3)/((n+1)*(n+2))*D (V x) n := by
  unfold D E
  rw [normalized hx n, normalized hx (n+1), normalized hx (n+2)]
  push_cast
  rw [show (n:ℝ)+1+3 = n+4 by ring,show (n:ℝ)+2+1 = n+3 by ring,
      show (n:ℝ)+2+2 = n+4 by ring,show (n:ℝ)+1+1 = n+2 by ring,
      show (n:ℝ)+1+2 = n+3 by ring,show (n:ℝ)+2+3 = n+5 by ring]
  unfold H J L gain gain2
  field_simp
  ring

end
end Sun
