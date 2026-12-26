import Mixing
import Endpoint
import Operator

/-! Relative entropy, marked copies, and even theta graphs. -/

namespace Theta
open Real
noncomputable section

variable {V : Type} [Fintype V] [Nonempty V]

/-- Relative entropy separates the change of marginal from the joint law.
Both entropies use uniform reference measures. -/
theorem gluing_entropy (W : Host V) (s : Spine) (m : ℕ) (hp : 0 < p W) :
    (m + 2 : ℝ) * ((size s - 1 : ℕ) : ℝ) * degKL W +
      (m + 1 : ℝ) * jointKL W s ≤ logGap W s m := by
  let A := (m + 2 : ℝ) * ((size s - 1 : ℕ) : ℝ) * degKL W
  have hm : (0 : ℝ) < m+1 := by positivity
  have h := endpoint_dual W s hp ((logGap W s m - A) / (m+1 : ℝ) * p W) (by
    intro z hz
    rw [← div_le_iff₀ hp, le_div_iff₀ hm]
    change _ ≤ _ - (m + 2 : ℝ) * ((size s - 1 : ℕ) : ℝ) * degKL W
    linarith only [log_moment_test W s m hp z hz])
  rw [mul_comm (p W), mul_le_mul_iff_left₀ hp, le_div_iff₀ hm] at h
  dsimp only [A] at h
  linarith only [h]

/-- Additional marked vertices can be forgotten before applying the estimate. -/
theorem marked_entropy (W : Host V) (t : MarkSpine) (m : ℕ) (hp : 0 < p W) :
    let s := forgetSpine t
    (m + 2 : ℝ) * ((size s - 1 : ℕ) : ℝ) * degKL W +
      (m + 1 : ℝ) * jointKL W s ≤
        log (markMoment W t (m+2) / (p W ^ size s) ^ (m+2)) := by
  dsimp only
  exact (gluing_entropy W _ m hp).trans (log_le_log
    (div_pos (moment_pos W _ m hp) (by positivity))
    (div_le_div_of_nonneg_right (moment_le_markMoment W t _) (by positivity)))

theorem marked_cut (W : Host V) (t : MarkSpine) (m : ℕ) (hp : 0 < p W)
    (a b : V → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1) :
    let s := forgetSpine t
    (m + 1 : ℝ) * (cut W a b / p W) ^ (2 * len s) ≤
      4 ^ len s * log (markMoment W t (m+2) / (p W ^ size s) ^ (m+2)) :=
  transfer_log W _ m hp a b ha hb _ (moment_le_markMoment W t _)

/-- Here a and b are arbitrary selected half-lengths. Choosing the shortest
two gives the girth exponent. -/
theorem theta_cut (W : Host V) (a b : ℕ) (L : List ℕ)
    (ha : 0 < a) (hb : 0 < b) (hL : ∀ k ∈ L, 0 < k) (hp : 0 < p W)
    (u v : V → ℝ) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    (cut W u v / p W) ^ (2 * (a+b)) ≤ 4 ^ (a+b) *
      log (evenTheta W a b L / p W ^ (2 * (a + b + L.sum))) := by
  obtain ⟨s, hs, he, ht⟩ := fold_theta W a b L ha hb hL
  have h := transfer_log W s 0 hp u v hu hv _ ht
  rw [size, hs, he, Nat.cast_zero, zero_add, one_mul, zero_add, ← pow_mul,
    Nat.mul_comm (a+b+L.sum)] at h
  exact h

theorem theta_lower (W : Host V) (a b : ℕ) (L : List ℕ)
    (ha : 0 < a) (hb : 0 < b) (hL : ∀ k ∈ L, 0 < k) :
    p W ^ (2 * (a + b + L.sum)) ≤ evenTheta W a b L := by
  obtain ⟨s, hs, he, ht⟩ := fold_theta W a b L ha hb hL
  have h := (moment_lower W s 0).trans ht
  rwa [size, hs, he, zero_add, ← pow_mul, Nat.mul_comm (a+b+L.sum)] at h

theorem theta_operator (W : Host V) (a b : ℕ) (L : List ℕ)
    (ha : 0 < a) (hb : 0 < b) (hL : ∀ k ∈ L, 0 < k) (hp : 0 < p W)
    (f : V → ℝ) (hf : energy f ≤ 1) :
    p W ^ (2 * (a+b+L.sum) - 1) * (p W ^ L.sum) ^ 2 *
      energy (fun x => step W f x - p W * avg f) ^ (a+b) ≤
      4 ^ (a+b) * (4 * (L.sum : ℝ) ^ 2 + 2) *
      (evenTheta W a b L - p W ^ (2 * (a+b+L.sum))) := by
  obtain ⟨s, hs, he, ht⟩ := fold_theta W a b L ha hb hL
  have h := spine_operator W s 0 (by rw [size, hs]; omega) hp f hf
  simp only [surplus, size, hs, he, pow_zero, one_mul, zero_add] at h
  rw [← pow_mul (p W) (a+b+L.sum), Nat.mul_comm (a+b+L.sum)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) (by positivity))

/-- Simultaneous contribution from all pairs of total half-length g. -/
theorem regular_coefficient (W : Host V) (L : List ℕ) (hr : ∀ x, deg W x = p W)
    (hL : ∀ k ∈ L, 0 < k) (g : ℕ) (u v : V → ℝ)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    (pairCount g L : ℝ) * p W ^ (2 * (L.sum - g)) * (4 * |cut W u v|) ^ (2*g) ≤
      theta W (L.map fun k => 2 * k) - p W ^ (2 * L.sum) := by
  have h := regular_cut W L hr hL u v hu hv
  rw [le_sub_iff_add_le, add_comm]
  exact le_trans (add_le_add le_rfl
    (pairScore_count (p W) (p_lo W) g (fun n => (4 * |cut W u v|) ^ (2*n))
      (fun _ => by positivity) L)) h

theorem regular_operator_coefficient (W : Host V) (L : List ℕ) (hr : ∀ x, deg W x = p W)
    (hL : ∀ k ∈ L, 0 < k) (g : ℕ) (f : V → ℝ) (hf : energy f ≤ 1) :
    (pairCount g L : ℝ) * p W ^ (2 * (L.sum - g)) *
      energy (fun x => step W f x - p W * avg f) ^ g ≤
      theta W (L.map fun k => 2 * k) - p W ^ (2 * L.sum) := by
  have h := regular_operator W L hr hL f hf
  rw [le_sub_iff_add_le, add_comm]
  exact le_trans (add_le_add le_rfl (pairScore_count (p W) (p_lo W) g
    (fun n => energy (fun x => step W f x - p W * avg f) ^ n)
    (fun _ => pow_nonneg (energy_nonneg _) _) L)) h

end
end Theta
