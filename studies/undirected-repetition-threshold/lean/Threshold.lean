import URT
import Endpoint

namespace URT.Paper

/-- Currie and Mol, Conjecture 1. All parameters in the infimum
are real, restricted to the interval specified in the paper. -/
theorem conjecture_one (k : ℕ) (hk : 4 ≤ k) :
    threshold k = ((k : ℝ)-1)/(k-2) :=
  infimum hk (upper k hk)

theorem full_interval (k : ℕ) (hk : 4 ≤ k) :
    avoidable k = Set.Ioc (((k : ℝ)-1)/(k-2)) 2 := by
  rw [interval hk (upper k hk),formula hk]

theorem endpoint (k : ℕ) (hk : 4 ≤ k) :
    ∃ u : Stream k, plusFree u (((k : ℝ)-1)/(k-2)) ∧
      ∃ x y z, repetition u x y z ∧ exponent x y z = ((k : ℝ)-1)/(k-2) := by
  obtain ⟨u,h⟩ := upper k hk
  have a := (safe_iff hk u).mp h
  obtain ⟨x,y,z,e,b⟩ := forced hk u
  rw [← formula hk]
  exact ⟨u,a,x,y,z,e,le_antisymm (a x y z e) b⟩

theorem actual_infimum (k : ℕ) (hk : 4 ≤ k) :
    sInf {α : ℝ | 1 < α ∧ α ≤ 2 ∧ ∃ u : ℕ → Fin k,
      ∀ x y z : List (Fin k), (x ≠ [] ∧ (z = x ∨ z = x.reverse) ∧
        ∃ i, piece u i (x ++ y ++ z).length = x ++ y ++ z) →
        ((x ++ y ++ z).length : ℝ) / (x ++ y).length < α} =
      ((k : ℝ)-1)/(k-2) :=
  conjecture_one k hk

end URT.Paper
