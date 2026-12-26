import Condition
import Examples

/-! Fixed-node approximation in truncated power moments. The main geometric
criterion is `attainment`, and `gap_classification` describes its failure set.
Here we identify all optimizers, including the signs of their residuals. -/

noncomputable section
namespace Prony

variable {n : ℕ} {L U t z e : ℝ} {m p q d : ℕ → ℝ} {x a y b : Fin n → ℝ}

/-- A global minimizer determines both the data and the entire ordered rule,
even when some measurements are exact or the center is inadmissible. -/
theorem best_unique (hL : 0 ≤ L) (hd : ∀ k, k < 2*n → 0 ≤ d k)
    (hd' : ∃ k, k < 2*n ∧ 0 < d k) (h : Best n L U m d z e)
    (hx : Rule L U p x a) (hy : Rule L U q y b)
    (hp : Box n m (scaled e d) p) (hq : Box n m (scaled e d) q)
    (hi : ∃ i, x i = z) (hj : ∃ j, y j = z) :
    (∀ k, k < 2*n → p k = q k) ∧ x = y ∧ a = b := by
  obtain ⟨i, rfl⟩ := hi
  obtain ⟨j, hj⟩ := hj
  exact corner_rigid hL hx ((best_iff_corner hL hd hd' h.1 hx hp i).mp h)
    hy hq i j hj.symm

/-- The exact optimal data are a signed point evaluation added at -t.
The fitted rule itself still lies strictly inside the given positive interval. -/
theorem best_observations (hn : 0 < n) (hL : 0 ≤ L) (hx : Rule L U m x a)
    (ht : 0 ≤ t) (hz : ∀ i, x i ≠ z) (h : Best n L U m (fun k => t^k) z e)
    (hy : Rule L U p y b) (hp : Box n m (budget e t) p) (hj : ∃ j, y j = z) :
    response x a t z ≠ 0 ∧
    ∀ k, k < 2*n → p k = m k + (response x a t z)⁻¹ * (-t)^k := by
  have htest := (attainment hn hL hx ht hz).mp h
  obtain ⟨hA, hB⟩ := response_endpoints hn hL hx ht
  obtain ⟨hne, hr⟩ := (scalar_window hA hB).mpr htest.1
  obtain ⟨u, c, hu⟩ := (signed_rule hn hx _ _).mpr hr
  have hi : ∃ i, u i = z := by
    rw [← det_lower_zero hu, secular hx hz, mul_assoc, ← response, inv_mul_cancel₀ hne,
      sub_self, mul_zero]
  have hmem : Box n m (budget e t) (low m (budget (response x a t z)⁻¹ t)) := by
    rw [htest.2]
    exact signed_mem _ _ ht _
  have hf := best_unique hL (fun k _ => pow_nonneg ht k)
    ⟨0, by omega, by simp⟩ h hy hu hp hmem hj hi
  refine ⟨hne, fun k hk => ?_⟩
  rw [hf.1 k hk, low, budget, neg_pow]
  ring

end Prony
