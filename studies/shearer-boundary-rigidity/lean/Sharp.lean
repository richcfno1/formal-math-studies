import Boundary
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two-vertex tests of sharpness

On a fixed edge, conjugate activities give a quadratic residual at a
positive boundary point. A different perturbation of unequal activities
tests the universal constant in the estimate on the whole polydisc.
-/

open Finset
noncomputable section
namespace Shearer

theorem edge_univ : (univ : Finset Bool) = {false, true} := by
  ext i
  cases i <;> simp

theorem edge_eval {R : Type*} [CommRing R] (x : Bool → R) :
    Z ⊤ x univ = 1 - x true - x false := by
  rw [edge_univ, Z_insert ⊤ x (show false ∉ ({true} : Finset Bool) by simp)]
  have h := Z_insert ⊤ x (notMem_empty true)
  have ha : away (⊤ : SimpleGraph Bool) {true} false = ∅ := by
    ext i
    cases i <;> simp [away, SimpleGraph.top_adj]
  rw [ha, Z_empty, mul_one]
  simp [away, Z_empty] at h
  exact congrArg (fun a => a - x false) h

theorem edge_boundary {p : Bool → ℝ} (hp : ∀ i, 0 < p i)
    (hs : p false + p true = 1) : Boundary ⊤ p := by
  refine ⟨hp, ?_, ?_⟩
  · rw [edge_eval]
    linarith only [hs]
  intro T ht
  obtain ⟨v, _, hv⟩ := ssubset_iff_exists_subset_erase.mp (ssubset_univ_iff.mpr ht)
  rw [edge_univ] at hv
  cases v
  · simp only [erase_insert (show false ∉ ({true} : Finset Bool) by simp)] at hv
    rcases subset_singleton_iff.mp hv with rfl | rfl
    · rw [Z_empty]
      exact zero_lt_one
    rw [singleton_eval]
    linarith only [hs, hp false]
  · rw [show ({false, true} : Finset Bool).erase true = {false} by decide] at hv
    rcases subset_singleton_iff.mp hv with rfl | rfl
    · rw [Z_empty]
      exact zero_lt_one
    rw [singleton_eval]
    linarith only [hs, hp true]

def edgeArc (t : ℝ) (i : Bool) : ℂ :=
  ⟨1/2 - t^2, if i then t * √(1 - t^2) else -(t * √(1 - t^2))⟩

theorem edge_arc_exact {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    Boundary ⊤ (fun _ : Bool => (1/2 : ℝ)) ∧
    (∀ i, ‖edgeArc t i‖ = 1/2) ∧
    (∀ i, ‖edgeArc t i - (1/2 : ℂ)‖ = t) ∧
    ‖Z ⊤ (edgeArc t) univ‖ = 2 * t^2 := by
  have hs : 0 ≤ 1 - t^2 := by nlinarith
  refine ⟨edge_boundary (by intro; norm_num) (by norm_num), ?_, ?_, ?_⟩
  · intro i
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    cases i <;> simp only [edgeArc, Bool.false_eq_true, ite_false, ite_true] <;>
      nlinarith only [congrArg (fun a => t^2 * a) (Real.sq_sqrt hs)]
  · intro i
    apply (sq_eq_sq₀ (norm_nonneg _) ht.le).mp
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    cases i <;> norm_num [edgeArc] <;>
      nlinarith only [congrArg (fun a => t^2 * a) (Real.sq_sqrt hs)]
  · have he : Z ⊤ (edgeArc t) univ = ((2 * t^2 : ℝ) : ℂ) := by
      rw [edge_eval]
      apply Complex.ext <;> norm_num [Complex.sub_re, Complex.sub_im, edgeArc, pow_two]
      ring
    rw [he, Complex.norm_of_nonneg (by positivity)]

/-- No exponent above one half holds even locally at this fixed boundary
point. Both coordinates of the witness lie within the prescribed radius. -/
theorem exponent_sharp {α K ε : ℝ} (ha : 1/2 < α) (hK : 0 < K) (he : 0 < ε) :
    ∃ z : Bool → ℂ, (∀ i, ‖z i‖ = 1/2) ∧ (∀ i, ‖z i - (1/2 : ℂ)‖ < ε) ∧
      K * ‖Z ⊤ z univ‖ ^ α < ‖z false - (1/2 : ℂ)‖ := by
  let A := K * (2 : ℝ) ^ α
  let d := 2 * α - 1
  have hd : 0 < d := by unfold d; linarith
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨t, ht, hbound⟩ := exists_between
    (show 0 < min (min ε 1) ((A⁻¹) ^ (d⁻¹)) from
      lt_min (lt_min he zero_lt_one) (Real.rpow_pos_of_pos (inv_pos.mpr hA) _))
  obtain ⟨hte, ht1⟩ := lt_min_iff.mp (lt_min_iff.mp hbound).1
  obtain ⟨_, hm, hc, hr⟩ := edge_arc_exact ht ht1
  refine ⟨edgeArc t, hm, fun i => (hc i).trans_lt hte, ?_⟩
  have hsmall := Real.rpow_lt_rpow ht.le (lt_min_iff.mp hbound).2 hd
  rw [Real.rpow_inv_rpow (inv_nonneg.mpr hA.le) hd.ne'] at hsmall
  have hprod := mul_lt_mul_of_pos_left hsmall hA
  rw [mul_inv_cancel₀ hA.ne'] at hprod
  have hpow : (t^2) ^ α = t ^ d * t := by
    rw [← Real.rpow_natCast_mul ht.le, show (↑(2 : ℕ) : ℝ) * α = d + 1 by unfold d; norm_num,
      Real.rpow_add ht, Real.rpow_one]
  rw [hr, hc, Real.mul_rpow (by norm_num) (sq_nonneg _), hpow, ← mul_assoc, ← mul_assoc]
  exact (mul_lt_mul_of_pos_right hprod ht).trans_eq (one_mul _)

theorem no_linear_bound {K : ℝ} (hK : 0 < K) :
    ∃ z : Bool → ℂ, (∀ i, ‖z i‖ = 1/2) ∧
      K * ‖Z ⊤ z univ‖ < ‖z false - (1/2 : ℂ)‖ := by
  obtain ⟨z, hz, _, hlt⟩ := exponent_sharp (α := 1) (by norm_num) hK zero_lt_one
  exact ⟨z, hz, by simpa only [Real.rpow_one] using hlt⟩

/-- Even restricting to positive two-vertex boundary points, the universal
constant 2 in `boundary_stability` cannot be reduced on the closed polydisc. -/
theorem constant_sharp {C : ℝ} (hC : C < 2) :
    ∃ (p : Bool → ℝ) (z : Bool → ℂ), Boundary ⊤ p ∧ (∀ i, ‖z i‖ = p i) ∧
      C * p false * ‖Z ⊤ z univ‖ <
        ‖z false - (p false : ℂ)‖ ^ 2 * Z ⊤ p (univ.erase false) := by
  obtain ⟨x, hx, hx1⟩ := exists_between (max_lt zero_lt_one
    (show C / 2 < 1 by linarith))
  obtain ⟨hx0, hcx⟩ := max_lt_iff.mp hx
  let p (i : Bool) := if i then 1 - x else x
  let z (i : Bool) : ℂ := if i then ((1 - x : ℝ) : ℂ) else -(x : ℂ)
  have hp : ∀ i, 0 < p i := by
    intro i
    cases i
    · exact hx0
    · exact sub_pos.mpr hx1
  refine ⟨p, z, edge_boundary hp (by simp [p]), ?_, ?_⟩
  · intro i
    cases i
    · exact (norm_neg _).trans (Complex.norm_of_nonneg hx0.le)
    · exact Complex.norm_of_nonneg (sub_nonneg.mpr hx1.le)
  have he : Z ⊤ z univ = ((2 * x : ℝ) : ℂ) := by
    rw [edge_eval]
    simp [z]
    ring
  have hd : z false - (p false : ℂ) = -((2 * x : ℝ) : ℂ) := by
    simp [z, p]
    ring
  rw [he, hd, norm_neg, Complex.norm_of_nonneg (by positivity),
    edge_univ, erase_insert (show false ∉ ({true} : Finset Bool) by simp), singleton_eval]
  change C * x * (2*x) < (2*x)^2 * (1 - (1-x))
  linarith only [mul_pos (show 0 < 2*x - C by linarith) (sq_pos_of_pos hx0)]

end Shearer
