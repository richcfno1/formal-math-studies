import Analysis
namespace Curved
noncomputable section
open Filter Asymptotics

def curve (p : ℝ) (N : ℕ) : ℝ → ℝ := fun x => f p (x+N)
def path (p : ℝ) (N : ℕ) : ℕ → ℕ := fun n => seq p (n+N)

theorem increment {x p : ℝ} (hx : 0<x) (hp : 1≤p) :
    f p x + x^(p-1) ≤ f p (x+1) := by
  have e (y : ℝ) (hy : 0<y) : f p y = y*y^(p-1) := by
    have h := Real.rpow_add hy 1 (p-1)
    rw [Real.rpow_one,show 1+(p-1)=p by ring] at h
    exact h
  rw [e x hx,e (x+1) (by positivity),←add_one_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le (by linarith)
    (by linarith)) (by positivity)

theorem rising {p : ℝ} {k N : ℕ} (hp : 1<p) (hk : 0<k)
    (he : p ≤ (p-1)*k) (hN : start k ≤ N) : StrictMono (path p N) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h : start k ≤ n+N := by omega
  have h₀ : 0<n+N := lt_of_lt_of_le (by unfold start;positivity) h
  have l := bound hp.le hk he h
  have j := increment (show (0:ℝ)<↑(n+N) by exact_mod_cast h₀) hp.le
  unfold path
  rw [show n+1+N=n+N+1 by omega]
  apply (Nat.cast_lt (α:=ℝ)).mp
  apply lt_of_le_of_lt _ (above (f p (↑(n+N+1:ℕ))))
  rw [Nat.cast_add (n+N),Nat.cast_one]
  exact le_trans (by linarith) j

theorem positive (p : ℝ) (N n : ℕ) : 0 < path p N n := by
  unfold path seq snap
  exact lt_of_le_of_lt (Nat.zero_le _) (distance _).1

theorem inNet (p : ℝ) (N n : ℕ) : Net (path p N n) := covered _

theorem fits (p : ℝ) (N n : ℕ) : curve p N n < path p N n := by
  unfold curve path seq
  rw [Nat.cast_add]
  exact above _

end
end Curved
