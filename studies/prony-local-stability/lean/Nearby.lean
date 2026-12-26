import Extrema
import Radius

/-! Feasibility on segments and around a single interior rule. -/

noncomputable section
namespace Prony
open Finset

variable {n : ℕ} {L U z : ℝ} {p q : ℕ → ℝ} {x a y b : Fin n → ℝ}

/-- Convex combinations preserve the strict inequalities on the whole space. -/
lemma pd_segment (hp : PD n p) (hq : PD n q) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {r : ℕ → ℝ} (he : ∀ k, r k = (1 - t) * p k + t * q k) : PD n r := by
  intro v hv
  have hf : form r v = (1 - t) * form p v + t * form q v := by
    simp only [form, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [he]
    ring
  rw [hf]
  rcases ht.1.eq_or_lt with h | h
  · subst t
    simpa using hp v hv
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht.2) (hp v hv).le) (mul_pos h (hq v hv))

/-- A pair of feasible moment vectors brackets every intermediate value of any
fixed node, even if the two vectors are incomparable in alternating order. -/
theorem local_bracket (hL : 0 ≤ L) (hx : Rule L U p x a) (hy : Rule L U q y b)
    (i : Fin n) (hl : x i ≤ z) (hu : z ≤ y i) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ u c : Fin n → ℝ,
      Rule L U (fun k => (1 - t) * p k + t * q k) u c ∧ u i = z := by
  have hn := Nat.zero_lt_of_lt i.isLt
  refine statistic_range hx hy
    (fun _ _ _ _ _ H G => (rule_unique hL H G (fun _ _ => rfl)).1)
    ?_ hn (fun u _ => u i) (by unfold Function.uncurry; fun_prop) hl hu
  intro t ht
  refine quadrature hn ((hx.left i).trans (hx.right i)) ?_ ?_
  · apply pd_segment (rule_pd hx).1 (rule_pd hy).1 ht
    intro k
    unfold lower
    ring
  · apply pd_segment (rule_pd hx).2 (rule_pd hy).2 ht
    intro k
    unfold upper
    ring

/-- An explicit positive uniform moment radius exists at every interior rule. -/
theorem open_box (hL : 0 ≤ L) (hx : Rule L U p x a) (hn : 0 < n) :
    ∃ e : ℝ, 0 < e ∧ Robust n L U p (budget e 1) := by
  let A := (1 + L) * kernel x (fun i => (x i - L) * a i) 1
  let B := (1 + U) * kernel x (fun i => (U - x i) * a i) 1
  let D := |A| + |B| + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_lt_one
  have hLU := (hx.left ⟨0, hn⟩).trans (hx.right ⟨0, hn⟩)
  refine ⟨D⁻¹, inv_pos.mpr hD,
    (exact_radius hn hL hLU hx (inv_pos.mpr hD).le zero_le_one).mpr ?_⟩
  rw [mul_assoc, mul_assoc]
  change D⁻¹ * A < 1 ∧ D⁻¹ * B < 1
  rw [inv_mul_lt_iff₀ hD, inv_mul_lt_iff₀ hD, mul_one]
  unfold D
  constructor <;> linarith only [le_abs_self A, le_abs_self B, abs_nonneg A, abs_nonneg B]

end Prony
