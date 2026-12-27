import Mutual
import Spike
import Rigidity

/-! The full two-parameter coefficient region for the logarithmic surplus. -/

namespace Theta
open Real

def ValidWeights (s : Spine) (m : ℕ) (A B : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] (W : Host V), 0 < p W →
    A * degKL W + B * jointKL W s ≤ logGap W s m

theorem regular_witness (s : Spine) (m : ℕ) (A B : ℝ) (h : ValidWeights s m A B) :
    B ≤ (m + 1 : ℝ) := by
  let σ := @id Bool
  have hi : Function.Involutive σ := fun _ => rfl
  have hr (x : Bool) : deg (involutionHost σ hi) x = p (involutionHost σ hi) :=
    (involution_degree σ hi x).trans (involution_density σ hi).symm
  have hp : 0 < p (involutionHost σ hi) := by rw [involution_density]; norm_num
  have ht := h _ hp
  obtain ⟨he, hk⟩ := involution_equality σ hi s m
  rw [regular_degKL _ hr, mul_zero, zero_add, he, hk, Fintype.card_bool, Nat.cast_ofNat] at ht
  exact le_of_mul_le_mul_right ht (log_pos (by norm_num))

/-- The two faces come from a two-loop regular graph and one loop with
one isolated vertex. Signed coefficients are allowed. -/
theorem entropy_region (s : Spine) (m : ℕ) (A B : ℝ) :
    ValidWeights s m A B ↔ B ≤ (m + 1 : ℝ) ∧
      A + 2 * B ≤ (m + 2 : ℝ) * ((size s - 1 : ℕ) : ℝ) + 2 * (m + 1 : ℝ) := by
  constructor
  · intro h
    refine ⟨regular_witness s m A B h, ?_⟩
    have ht := h spike (by rw [spike_density]; norm_num)
    rw [spike_gap, spike_degree_kl, spike_joint_kl] at ht
    apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1 : ℝ) < 2))
    linarith only [ht]
  · rintro ⟨hb, hc⟩ V _ _ W hp
    have h₁ := mul_le_mul_of_nonneg_right hc (degKL_nonneg W hp)
    have h₂ := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (joint_ge_twice W s hp))
    linarith only [h₁, h₂, gluing_entropy W s m hp]

end Theta
