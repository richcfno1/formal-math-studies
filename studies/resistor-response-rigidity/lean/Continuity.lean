import Binary
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-! A global shunt Lipschitz estimate and continuous interpolation between experiments. -/

namespace Shunt
open Finset
noncomputable section

variable {V : Type} [Fintype V] (A : Net V) {g h : V → ℝ}

theorem lipschitz (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) :
    |response A g - response A h| ≤ ∑ i, |g i - h i| := by
  rw [response_diff A hg hh]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i _
  obtain ⟨hu,hu'⟩ := volt_bounds A hg i
  obtain ⟨hv,hv'⟩ := volt_bounds A hh i
  rw [abs_mul, abs_mul, abs_of_pos hu, abs_of_pos hv]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hu.le) hv').trans
    (mul_le_of_le_one_right (abs_nonneg _) hu')

def blend (x y : V → ℝ) (t : ℝ) (i : V) := (1-t) * x i + t * y i

omit [Fintype V] in
theorem blend_nn (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : V) : 0 ≤ blend g h t i :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hg i)) (mul_nonneg ht.1 (hh i))

theorem continuous_blend (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) :
    ContinuousOn (fun t => response A (blend g h t)) (Set.Icc 0 1) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let L := ∑ i, |h i - g i|
  have hp : 0 < L + 1 := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => abs_nonneg _) zero_lt_one
  refine ⟨ε / (L + 1), div_pos hε hp, fun s hs hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  refine (lipschitz A (blend_nn hg hh hs) (blend_nn hg hh ht)).trans_lt ?_
  have he : ∀ i, |blend g h s i - blend g h t i| = |s-t| * |h i - g i| := by
    intro i
    rw [← abs_mul]
    congr 1
    unfold blend
    ring
  simp_rw [he, ← mul_sum]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show L ≤ L+1 by linarith) (abs_nonneg _))
    ((lt_div_iff₀ hp).mp hd)

end
end Shunt
