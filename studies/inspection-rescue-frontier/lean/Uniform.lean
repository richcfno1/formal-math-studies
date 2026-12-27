import Stability

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

def total (V : Type) [Fintype V] [LinearOrder V] : ℝ := Fintype.card (Equiv.Perm V)

def uniform (V : Type) [Fintype V] [LinearOrder V] : Search V :=
  (total V)⁻¹ • ∑ r, atom r

theorem total_pos : 0 < total V := by
  unfold total
  positivity

theorem uniform_apply (f : Equiv.Perm V → ℝ) :
    uniform V f = (total V)⁻¹ * ∑ r, f r := by
  simp [uniform, LinearMap.sum_apply, atom]

theorem uniform_prob : Prob (uniform V) := by
  constructor
  · rw [uniform_apply, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ total_pos.ne'
  · intro f h
    rw [uniform_apply]
    exact mul_nonneg (inv_pos.mpr total_pos).le (sum_nonneg fun x _ => h x)

theorem invariant (e : Equiv.Perm V) (f : Equiv.Perm V → ℝ) :
    uniform V (fun r => f (r * e)) = uniform V f := by
  rw [uniform_apply, uniform_apply]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulRight e) f)

theorem uniform_order (i j : V) : uniform V (earlier i j) = off i j / 2 := by
  have a := invariant (Equiv.swap i j) (earlier i j)
  have b : (fun r => earlier i j (r * Equiv.swap i j)) = earlier j i := by
    funext r
    simp [earlier]
  rw [b] at a
  linarith [compare_two (uniform_prob (V := V)) i j]

theorem uniform_last {i j k : V} (h : Valid i j k) :
    uniform V (last i j k) = uniform V (last j k i) := by
  have e := invariant (Equiv.swap i j) (last i j k)
  have a : (fun r => last i j k (r * Equiv.swap i j)) = last j i k := by
    funext r
    simp [last, earlier, off, h.2.2, h.2.1, Equiv.swap_apply_of_ne_of_ne h.2.1.symm h.2.2.symm]
  rw [a, last_swap (uniform V) j] at e
  exact e.symm

theorem uniform_balanced : Balanced (uniform V) := by
  constructor
  · intro i
    simp only [rank, uniform_order, div_eq_mul_inv, ← sum_mul, off_sum]
  intro i j k h
  have e := compare_three (uniform_prob (V := V)) i j k
  rw [tri_eq _ _ _ h] at e
  linarith [uniform_last h, uniform_last (cycle h)]

end Rescue
