import SuperTransfer

/-!
# A second root exponentially close to the first

The centre weight can increase from the bulk value up to 3/16.
At scale one the
two identical arm factors leave a strictly negative residual. Estimates
on the two sides of one give a positive lower interval and another
real root on the right.
-/

open Finset SimpleGraph
noncomputable section
namespace Shearer

def tunnelValue (q d : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  half q t k ^ 2 - t * d * half q t (k-1) ^ 2

variable {q t d : ℝ} {k : ℕ}

theorem tunnel_eval (hk : 0 < k) (q d t : ℝ) :
    Z (pathGraph (k+k+1)) (fun i => t * pathWeight k (1-q) (q*(1-q)) d i)
      univ = tunnelValue q d k t :=
  path_factor hk _ _ _ _

theorem tunnel_continuous (q d : ℝ) (k : ℕ) : Continuous (tunnelValue q d k) :=
  ((half_continuous q k).pow 2).sub
    ((continuous_id.mul continuous_const).mul ((half_continuous q (k-1)).pow 2))

theorem tunnel_neg (hq : 0 < q) (hQ : q ≤ 1 / 4) (hk : 0 < k)
    (hd : q * (1-q) ≤ d) :
    tunnelValue q d k 1 < 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [tunnelValue, half_one, half_one, Nat.succ_sub_one, pow_succ q n]
  have h : 0 < 1 - 2*q := by linarith
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (q^n)),
    mul_pos (mul_pos hq h) (sq_pos_of_pos (pow_pos hq n))]

theorem tunnel_bulk (hq : 0 < q) (hQ : q ≤ 1 / 4) :
    0 < q * (1-q) ∧ q * (1-q) ≤ 3 / 16 := by
  exact ⟨mul_pos hq (by linarith), by nlinarith⟩

theorem tunnel_scale (hq : 0 < q) (hQ : q ≤ 1 / 4) (hk : 3 ≤ k) :
    0 < 2 * (q / (1-q)) ^ (k-1) ∧ 2 * (q / (1-q)) ^ (k-1) ≤ 1 / 3 := by
  have h : 0 < 1-q := by linarith
  have hr : q / (1-q) ≤ 1 / 3 := (div_le_iff₀ h).mpr (by linarith)
  refine ⟨by positivity, ?_⟩
  have h₁ := pow_le_pow_of_le_one (div_pos hq h).le (show q / (1-q) ≤ 1 by linarith)
    (show 2 ≤ k-1 by omega)
  exact le_trans (mul_le_mul_of_nonneg_left
    (h₁.trans (pow_le_pow_left₀ (div_pos hq h).le hr 2)) (by norm_num : (0 : ℝ) ≤ 2))
    (by norm_num)

theorem tunnel_left (hq : 0 < q) (hQ : q ≤ 1 / 4) (hk : 3 ≤ k)
    (hcap : d ≤ 3 / 16) (ht : 0 ≤ t)
    (hu : t ≤ 1 - 2 * (q / (1-q)) ^ (k-1)) : 0 < tunnelValue q d k t := by
  have ht₁ : t ≤ 1 := by linarith only [hu, (tunnel_scale hq hQ hk).1]
  obtain ⟨hl, hr⟩ := half_left hq hQ ht hu (by omega)
  have hw : t * d < 1 / 4 := by
    linarith only [ht₁, mul_le_mul_of_nonneg_left hcap ht]
  unfold tunnelValue
  linarith only [mul_lt_mul_of_pos_right hw (sq_pos_of_pos hl), pow_le_pow_left₀ hl.le hr 2]

theorem tunnel_right (hq : 0 < q) (hQ : q ≤ 1 / 4) (hk : 3 ≤ k)
    (hcap : d ≤ 3 / 16) :
    0 ≤ tunnelValue q d k (1 + 2 * (q / (1-q)) ^ (k-1)) := by
  let s := 1 + 2 * (q / (1-q)) ^ (k-1)
  have hs : s ≤ 4 / 3 := by unfold s; linarith only [(tunnel_scale hq hQ hk).2]
  obtain ⟨hb, hb'⟩ := tunnel_bulk hq hQ
  have hw : s * (q * (1-q)) ≤ 1 / 4 := by
    linarith only [hb', mul_le_mul_of_nonneg_right hs hb.le]
  have hr := half_right hq hQ (le_refl s) hw (k := k) (by omega)
  have he : |half q s (k-1)| ≤ -(2 * half q s k) := by linarith only [hr]
  have he' := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs, neg_sq] at he'
  have hs₀ : 0 ≤ s := by unfold s; linarith only [(tunnel_scale hq hQ hk).1]
  have hd : s * d ≤ 1 / 4 := by linarith only [hs, mul_le_mul_of_nonneg_left hcap hs₀]
  change 0 ≤ half q s k ^ 2 - s * d * half q s (k-1) ^ 2
  linarith only [he', mul_le_mul_of_nonneg_right hd (sq_nonneg (half q s (k-1)))]

theorem path_tunnelling_scaled {q r : ℝ} {k : ℕ} (hq : 0 < q) (hQ : q ≤ 1 / 4) (hk : 3 ≤ k)
    (hr : 1 ≤ r) (hcap : r*(q*(1-q)) ≤ 3/16) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 - 2 * (q / (1-q)) ^ (k-1) →
      0 < Z (pathGraph (k+k+1)) (fun i => t * pathWeight k (1-q) (q*(1-q)) (r*(q*(1-q))) i)
        univ) ∧
    Z (pathGraph (k+k+1)) (pathWeight k (1-q) (q*(1-q)) (r*(q*(1-q)))) univ < 0 ∧
    ∃ t : ℝ, 1 < t ∧ t ≤ 1 + 2 * (q / (1-q)) ^ (k-1) ∧
      Z (pathGraph (k+k+1)) (fun i => t * pathWeight k (1-q) (q*(1-q)) (r*(q*(1-q))) i)
        univ = 0 := by
  have hkp : 0 < k := by omega
  have hn := tunnel_neg hq hQ hkp (le_mul_of_one_le_left (tunnel_bulk hq hQ).1.le hr)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht hu
    rw [tunnel_eval hkp]
    exact tunnel_left hq hQ hk hcap ht hu
  · rw [← tunnel_eval hkp] at hn
    simpa only [one_mul] using hn
  · obtain ⟨t, ht, hz⟩ := intermediate_value_Icc
      (le_add_of_nonneg_right (tunnel_scale hq hQ hk).1.le)
      (tunnel_continuous q (r*(q*(1-q))) k).continuousOn
      (show 0 ∈ Set.Icc _ _ from ⟨hn.le, tunnel_right hq hQ hk hcap⟩)
    refine ⟨t, lt_of_le_of_ne ht.1 ?_, ht.2, (tunnel_eval hkp q _ t).trans hz⟩
    rintro rfl
    exact hn.ne hz

theorem path_tunnelling (hq : 0 < q) (hQ : q ≤ 1 / 4) (hk : 3 ≤ k) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 - 2 * (q / (1-q)) ^ (k-1) →
      0 < Z (pathGraph (k+k+1)) (fun i => t * pathWeight k (1-q) (q*(1-q)) (q*(1-q)) i)
        univ) ∧
    Z (pathGraph (k+k+1)) (pathWeight k (1-q) (q*(1-q)) (q*(1-q))) univ < 0 ∧
    ∃ t : ℝ, 1 < t ∧ t ≤ 1 + 2 * (q / (1-q)) ^ (k-1) ∧
      Z (pathGraph (k+k+1)) (fun i => t * pathWeight k (1-q) (q*(1-q)) (q*(1-q)) i)
        univ = 0 := by
  simpa only [one_mul] using path_tunnelling_scaled hq hQ hk (r := 1) le_rfl
    (by simpa only [one_mul] using (tunnel_bulk hq hQ).2)

end Shearer
