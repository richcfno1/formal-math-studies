import Saturation
import Sharp

/-! A single shortcut attains the bound on the sum of odds. -/

namespace Kemeny

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {f : V → V} {q : ℝ}

theorem bypass_tight (hf : Tour f) (i : V) (hn : 2 ≤ Fintype.card V)
    (hq : 0 ≤ q) (h1 : q < 1) : Tight (bypass f i q) := by
  intro g hg
  obtain ⟨hgt, hw⟩ := mem_supported.mp hg
  have he := bypass_unique hf i hn hgt hw
  subst g
  have hs : 0 < 1 - q := by
    simpa [bypass, bypass_ne hf i hn] using step_pos (bypass_law _ _ hq h1.le) hg i
  have hc : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hd : 0 < (Fintype.card V : ℝ) - q := by linarith
  have ho : odds (bypass f i q) f = q / (1 - q) := by
    rw [odds, sum_eq_single_of_mem i (mem_univ i)]
    · simp [bypass, bypass_ne hf i hn]
    · intro x _ hx
      simp [bypass, change_ne hx]
  apply le_of_eq
  rw [ho, price, bypass_excess hf i hn h1.le]
  field_simp
  ring

end Kemeny
