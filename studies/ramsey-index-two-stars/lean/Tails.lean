import Repairs
import Stable

/-! Uniform repairs of all long exceptional lists. The pure prefix uses the
first four layers, then the largest bin. The final one to three layers each
place one edge in its same-color partner. -/
namespace Galaxy
variable {k a b c d : ℕ}

theorem fill (h : Pure 4 a b c d) (p : 4 ≤ k) :
    Layout k k 0 (a+(tri k-10)) b c d := by
  induction k, p using Nat.le_induction with
  | base => exact h.layout
  | succ k p ih =>
    have v := Layout.AB (u := k+1) (v := 0) ih (Nat.le_succ k) le_rfl rfl
    have l : 10 ≤ tri k := tri_mono.monotone p
    rw [tri_step,show a + (tri k + (k+1) - 10) = a + (tri k-10) + (k+1) by omega]
    exact v

theorem finish {r u f : ℕ} (p : 4 ≤ k) (t : 1 ≤ r) (m : r ≤ 3)
    (h : Pure 4 u f c d) (l : f+r = b) (n : u+f+c+d = 11)
    (e : a+b+c+d = tri (k+r)+1) : Fits (k+r) a b c d := by
  have v := fill h p
  have y := Layout.AB (u := k) (v := 1) v le_rfl (by omega) rfl
  have z := Layout.AB (u := k+1) (v := 1) y (by omega) le_rfl rfl
  have w := Layout.AB (u := k+2) (v := 1) z (by omega) le_rfl rfl
  have s : 10 ≤ tri k := tri_mono.monotone p
  interval_cases r
  · rw [tri_step] at e
    rw [show a = u + (tri k - 10) + k by omega,← l]
    exact ⟨_,_,y⟩
  · rw [tri_step (k+1),tri_step k] at e
    rw [show a = u + (tri k - 10) + k + (k+1) by omega,← l]
    exact ⟨_,_,z⟩
  · rw [tri_step (k+2),tri_step (k+1),tri_step k] at e
    rw [show a = u + (tri k - 10) + k + (k+1) + (k+2) by omega,← l]
    exact ⟨_,_,w⟩

theorem long (m : 7 ≤ k) (e : a+b+c+d = tri k+1)
    (p : Small b c d ∨ Small c b d ∨ Small c d b) : Fits k a b c d := by
  have q : (b=1 ∧ c=1 ∧ d=1) ∨ (b=1 ∧ c=2 ∧ d=2) ∨ (b=2 ∧ c=1 ∧ d=2) ∨
      (b=2 ∧ c=2 ∧ d=2) ∨ (b=2 ∧ c=3 ∧ d=3) ∨ (b=3 ∧ c=2 ∧ d=3) ∨
      (b=3 ∧ c=3 ∧ d=3) ∨ (b=4 ∧ c=4 ∧ d=4) := by
    unfold Small at p
    rcases p with p|p|p <;>
      rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
        ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
  rcases q with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show k = k-1+1 by omega] at e ⊢
    exact finish (r := 1) (by omega) (by decide) (by decide)
      (Pure.zero (a := 0) (b := 0) (c := 0) (d := 1)).C.A.A.A rfl rfl e
  · rw [show k = k-1+1 by omega] at e ⊢
    exact finish (r := 1) (by omega) (by decide) (by decide)
      (Pure.zero (a := 0) (b := 0) (c := 1) (d := 0)).C.D.A.A rfl rfl e
  · rw [show k = k-1+1 by omega] at e ⊢
    exact finish (r := 1) (by omega) (by decide) (by decide)
      (Pure.zero (a := 0) (b := 1) (c := 0) (d := 0)).C.D.A.A rfl rfl e
  · rw [show k = k-2+2 by omega] at e ⊢
    exact finish (r := 2) (by omega) (by decide) (by decide)
      (Pure.zero (a := 0) (b := 0) (c := 1) (d := 0)).C.D.A.A rfl rfl e
  · rw [show k = k-2+2 by omega] at e ⊢
    exact finish (r := 2) (by omega) (by decide) (by decide)
      (Pure.zero (a := 0) (b := 0) (c := 1) (d := 0)).A.C.D.A rfl rfl e
  · rw [show k = k-2+2 by omega] at e ⊢
    exact finish (r := 2) (by omega) (by decide) (by decide)
      (Pure.zero (a := 0) (b := 1) (c := 0) (d := 0)).A.C.D.A rfl rfl e
  · rw [show k = k-3+3 by omega] at e ⊢
    exact finish (r := 3) (by omega) (by decide) (by decide)
      (Pure.zero (a := 0) (b := 0) (c := 1) (d := 0)).A.C.D.A rfl rfl e
  · rw [show k = k-3+3 by omega] at e ⊢
    exact finish (r := 3) (by omega) (by decide) (by decide)
      (Pure.zero (a := 0) (b := 1) (c := 0) (d := 0)).C.A.C.D rfl rfl e

end Galaxy
