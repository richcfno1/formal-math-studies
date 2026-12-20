import Candidate
import Mathlib.Tactic.IntervalCases

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

theorem k3 (h : 3≤k) : term k (k+3)=k+6 := by
  rw [step (by omega : k+2≤k+2),k2,low (by omega : k+2-k<k)]
  omega

theorem k4 (h : 4≤k) : term k (k+4)=k+9 := by
  rw [step (by omega : k+2≤k+3),k3 (by omega),low (by omega : k+3-k<k)]
  omega

theorem k5 (h : 5≤k) : term k (k+5)=k+13 := by
  rw [step (by omega : k+2≤k+4),k4 (by omega),low (by omega : k+4-k<k)]
  omega

theorem k6 (h : 6≤k) : term k (k+6)=k+18 := by
  rw [step (by omega : k+2≤k+5),k5 (by omega),low (by omega : k+5-k<k)]
  omega

theorem k7 (h : 7≤k) : term k (k+7)=k+24 := by
  rw [step (by omega : k+2≤k+6),k6 (by omega),low (by omega : k+6-k<k)]
  omega

def Four (k d : ℕ) := term k (d+4) ≤ term k d + term k (d+1)

theorem small_band (hk : 9≤k) (b : 3≤n) (e : n≤k+3) : Four k n := by
  unfold Four
  by_cases q : n+4<k
  · rw [low q,low (by omega : n<k), low (by omega : n+1<k)]
    omega
  have h := k0 (by omega : 1≤k)
  have j := k1 k
  have l := k2 k
  have t := k3 (by omega : 3≤k)
  have w := k4 (by omega : 4≤k)
  have y := k5 (by omega : 5≤k)
  have z := k6 (by omega : 6≤k)
  have u := k7 (by omega : 7≤k)
  have : n+4=k ∨ n+4=k+1 ∨ n+4=k+2 ∨ n+4=k+3 ∨ n+4=k+4 ∨
         n+4=k+5 ∨ n+4=k+6 ∨ n+4=k+7 := by omega
  rcases this with a|a|a|a|a|a|a|a
  all_goals rw [a]
  · rw [low (by omega : n<k),low (by omega : n+1<k)]
    omega
  · rw [low (by omega : n<k),low (by omega : n+1<k)]
    omega
  · rw [low (by omega : n<k),low (by omega : n+1<k)]
    omega
  · rw [low (by omega : n<k),show n+1=k by omega]
    omega
  · rw [show n=k by omega]
    omega
  · rw [show n=k+1 by omega,show k+1+1=k+2 by omega]
    omega
  · rw [show n=k+2 by omega,show k+2+1=k+3 by omega]
    omega
  · rw [show n=k+3 by omega,show k+3+1=k+4 by omega]
    omega

theorem eight_small (b : 14≤n) (e : n≤22) : Four 8 n := by
  unfold Four
  interval_cases n <;> decide +kernel

theorem transfer (h : k+3≤n) (p : Four k (n-1)) (q : Four k (n-1-k)) :
    Four k n := by
  unfold Four at *
  rw [show n+4=(n-1+4)+1 by omega,step (by omega),show n-1+4-k=n-1-k+4 by omega,
     step (by omega : k+2≤n),show n-k=n-1-k+1 by omega]
  have j := step (by omega : k+2≤n-1)
  rw [show n-1+1=n by omega] at j p
  omega

theorem four (hk : 8≤k) (hn : 3≤n) (u : k=8 → 14≤n) : Four k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases b : 9≤k
    · by_cases r : n≤k+3
      · exact small_band b hn r
      exact transfer (by omega) (ih _ (by omega) (by omega) (by omega))
        (ih _ (by omega) (by omega) (by omega))
    obtain rfl : k=8 := by omega
    by_cases r : n≤22
    · exact eight_small (u rfl) r
    exact transfer (by omega) (ih _ (by omega) (by omega) (by omega))
      (ih _ (by omega) (by omega) (by omega))

end
end Lid
