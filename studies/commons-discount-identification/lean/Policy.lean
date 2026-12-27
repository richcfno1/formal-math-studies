import Equilibrium

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B : Tech J} {c q : J → ℝ} {d : ℝ}

variable {I : Type} [Fintype I] {δ η : I → ℝ} {X Q : I → J → ℝ} {g : J → ℝ}

omit [Fintype I] in
theorem odds_positive (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hQ : Shadows A c δ Q) (i : I) (j : J) : 0 < odds c Q i j :=
  div_pos (hc j) (premium_positive hA hc (hδ i) (hQ i) j)

theorem normalizer_positive (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hQ : Shadows A c δ Q) (j : J) : 0 < 1 + ∑ i, odds c Q i j :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun i _ => (odds_positive hA hc hδ hQ i j).le)

theorem residual_eq (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hQ : Shadows A c δ Q) : reserve (policy c Q) = residual c Q := by
  ext j
  unfold reserve policy
  rw [← sum_mul, sub_eq_iff_eq_add, ← one_add_mul]
  exact (mul_one_div_cancel (normalizer_positive hA hc hδ hQ j).ne').symm

theorem policy_nash (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hQ : Shadows A c δ Q) : Nash A g c δ (policy c Q) := by
  rw [nash_prices hA hc hδ hQ]
  have hr (j : J) : 0 < residual c Q j := one_div_pos.mpr (normalizer_positive hA hc hδ hQ j)
  refine ⟨⟨fun i j => mul_pos (odds_positive hA hc hδ hQ i j) (hr j),
    by rw [residual_eq hA hc hδ hQ]; exact hr⟩, ?_⟩
  intro i j
  rw [residual_eq hA hc hδ hQ, policy, odds, ← mul_assoc,
    mul_div_cancel₀ _ (premium_positive hA hc (hδ i) (hQ i) j).ne']

theorem policy_unique (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hQ : Shadows A c δ Q) (hx : Nash A g c δ X) : X = policy c Q := by
  have hp := ((nash_prices hA hc hδ hQ).mp hx).2
  have hu (i : I) (j : J) : X i j = odds c Q i j * reserve X j := by
    rw [odds, div_mul_eq_mul_div, eq_div_iff (premium_positive hA hc (hδ i) (hQ i) j).ne',
      mul_comm]
    exact hp i j
  have he (j : J) := sum_congr (s₁ := univ) rfl (fun i _ => hu i j)
  have hr (j : J) : reserve X j = residual c Q j := by
    rw [residual, eq_div_iff (normalizer_positive hA hc hδ hQ j).ne', mul_comm, add_mul,
      one_mul, sum_mul, ← he, reserve]
    ring
  exact funext fun i => funext fun j => by rw [hu, hr, policy]

theorem equilibrium_unique (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (g : J → ℝ) : ∃! X, Nash A g c δ X := by
  obtain ⟨Q,hQ⟩ := shadows_exist hA c hδ
  exact ⟨_, policy_nash hA hc hδ hQ, fun _ hx => policy_unique hA hc hδ hQ hx⟩

theorem equilibrium_strict (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (i : I) (u : J → ℝ) {y : ℕ → J → ℝ}
    (hy : Legal (opportunity X i) y) (hne : y ≠ repeatShare (X i)) :
    Beats A g u (opportunity X i) c (δ i) (repeatShare (X i)) y := by
  obtain ⟨Q,hQ⟩ := shadows_exist hA c hδ
  have hi := feasible_inside hx.1 i
  have he := (optimal_iff hA hc (hδ i) (hQ i) hi).mp (hx.2 i)
  exact strict_overtaking hA hc (hδ i) (hQ i) hi he hy hne g u

end Commons
