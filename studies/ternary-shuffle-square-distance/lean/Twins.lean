import Distance
import Mathlib.Analysis.Asymptotics.Theta

namespace Twins
open Asymptotics Filter

def Sublinear := (fun n : ℕ => (worst n : ℝ)) =o[atTop] (fun n => (n : ℝ))

theorem theta : (fun n : ℕ => (worst n : ℝ)) =Θ[atTop] (fun n => (n : ℝ)) := by
  constructor
  · apply IsBigO.of_bound 1
    apply Eventually.of_forall
    intro n
    simp only [Real.norm_natCast,one_mul]
    exact_mod_cast worst_upper n
  obtain ⟨C,_,h⟩ := linear
  apply IsBigO.of_bound ((↑(2*C)) : ℝ)
  apply eventually_atTop.mpr
  refine ⟨C,?_⟩
  intro n g
  simp only [Real.norm_natCast]
  exact_mod_cast h n g

theorem problem41_false : ¬ Sublinear := by
  intro h
  obtain ⟨C,b,g⟩ := linear
  have e : ∀ᶠ n : ℕ in atTop, (worst n : ℝ) ≠ 0 := by
    apply eventually_atTop.mpr
    refine ⟨C,?_⟩
    intro n hn
    have t := g n hn
    have a : worst n ≠ 0 := by
      intro v
      rw [v,mul_zero] at t
      omega
    exact_mod_cast a
  exact h.not_isBigO e.frequently theta.2

end Twins
