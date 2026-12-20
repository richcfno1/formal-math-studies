import Net
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Floor.Ring

namespace Curved
noncomputable section

open Filter Asymptotics

def f (p : ℝ) : ℝ → ℝ := fun x => x^p
def snap (x : ℝ) : ℕ := near ⌊x⌋₊
def seq (p : ℝ) (n : ℕ) := snap (f p n)


theorem above (x : ℝ) : x < snap x := Nat.lt_of_floor_lt (distance _).1

theorem realError {x : ℝ} {k : ℕ} (hx : start k ≤ x) :
    ((snap x : ℝ)-x)^k ≤ x := by
  have h₀ := le_trans (Nat.cast_nonneg (start k)) hx
  have l := Nat.floor_le h₀
  have u := (distance ⌊x⌋₊).1
  have v : ((near ⌊x⌋₊ - ⌊x⌋₊ : ℕ) : ℝ)^k ≤ ⌊x⌋₊ := by
    exact_mod_cast subpower (Nat.le_floor hx)
  apply le_trans _ (v.trans l)
  rw [Nat.cast_sub u.le]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (above x).le) (sub_le_sub_left l _) k

theorem chooseExponent {p ε : ℝ} (hp : 0<p) (hε : 0<ε) :
    ∃ k : ℕ, 0<k ∧ p ≤ ε*k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (p/ε)
  have h₀ : (0:ℝ)<k := lt_trans (by positivity) hk
  exact ⟨k,by exact_mod_cast h₀,by rw [mul_comm];exact ((div_lt_iff₀ hε).mp hk).le⟩

theorem bound {p ε : ℝ} {n k : ℕ} (hp : 1≤p) (hk : 0<k)
    (he : p≤ε*k) (hn : start k ≤ n) : (seq p n : ℝ)-f p n ≤ (n:ℝ)^ε := by
  have hn₀ : 1≤n := le_trans (Nat.one_le_iff_ne_zero.mpr (by unfold start;positivity)) hn
  have hn₁ : 1≤(n:ℝ) := by exact_mod_cast hn₀
  have h : (start k : ℝ) ≤ f p n := by
    apply (Nat.cast_le.mpr hn).trans
    simpa only [Real.rpow_one,f] using (Real.rpow_le_rpow_of_exponent_le hn₁ hp)
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  exact (realError h).trans (Real.rpow_le_rpow_of_exponent_le hn₁ he)

end
end Curved
