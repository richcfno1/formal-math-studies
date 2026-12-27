import EndpointClass
import Envelope
import ForestSurvival
import TriangleThreshold

/-!
Sharp stability for a uniformly bounded excess of the random-target time.
See Envelope for the two exact minimax formulations and Profile, Radius,
TriangleClass and EndpointClass for rigidity statements.
-/
namespace Kemeny
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ}

/-- Sum of the tail probabilities for a target drawn from v, starting at a. -/
def targetTime (P : V → V → ℝ) (v : V → ℝ) (a : V) : ℝ :=
  ∑' k, ∑ j, v j * survival P j k a

/-- Probabilistic version with no determinant or forest hypothesis.
Hitting the starting state costs zero. -/
theorem random_target_stability (hp : Law P) (hi : Irreducible P)
    (hn : 2 ≤ Fintype.card V) {v : V → ℝ} (hv : Stationary P v) (a : V)
    (hx : 2 * targetTime P v a < Fintype.card V) :
    let n : ℝ := Fintype.card V
    let x := 2 * targetTime P v a - (n - 1)
    0 ≤ x ∧ ∃ f : V → V, (∀ i j, ∃ k : ℕ, f^[k] i = j) ∧
      (∀ i, 0 < P i (f i)) ∧
      (∑ i, (1 - P i (f i)) / P i (f i)) ≤ n * x / ((n - 1) * (1 - x)) ∧
      ∀ i, rowTV P f i ≤ n * x / (n - 1 + x) := by
  have h : targetTime P v a = constant P := (random_target hp hi hv a).tsum_eq
  rw [h] at hx ⊢
  obtain ⟨h0,f,hf,hs,ho,hr⟩ := stability hp hi hn rfl (by linarith)
  exact ⟨h0,f,tour_iff_iterate.mp hf,hs,ho,hr⟩

end
end Kemeny
