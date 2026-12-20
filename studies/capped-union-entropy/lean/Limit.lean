import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Amplification at the half-frequency threshold

First increase the exponent k until the excess E is a small fraction of the
block size B. Then increase the independent exponent t until log (N^t)
accounts for almost all of the logarithm of the family size.
-/

namespace Capped
open Filter

theorem choose_odd {v : ℝ} (hv : v < 1) (d : ℕ) (hd : 1 < d) :
    ∃ s w : ℕ, 1 ≤ s ∧ 2 ≤ w ∧ 2*s+1 = w*d+1 ∧
      max v (1/2) < 1 - 1/(↑(2*s+1 : ℕ) : ℝ) := by
  have h : max v (1/2) < 1 := max_lt hv (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - max v (1/2)))
  have h₁ : 1 ≤ d := hd.le
  have h₂ : n+1 ≤ (n+1)*d := Nat.le_mul_of_pos_right (n+1) h₁
  refine ⟨(n+1)*d, 2*(n+1), by omega, by omega, by rw [mul_assoc], ?_⟩
  rw [lt_sub_comm, one_div_lt (by positivity) (sub_pos.mpr h)]
  exact hn.trans (by exact_mod_cast (show n < 2*((n+1)*d)+1 by omega))

theorem slack {R v : ℝ} (hR : 0 < R) (hv : v < 1 - 1/R) (a : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ*a < 1 ∧ v*(R+δ)^2*(1+δ) < R*(R-1) := by
  have h₀ : v*(R+0)^2*(1+0) < R*(R-1) := by
    have h := (div_lt_iff₀ hR).mp (lt_sub_comm.mp hv)
    linarith only [mul_lt_mul_of_pos_left h hR]
  have h₁ : ContinuousAt (fun x : ℝ => 2*x*a) 0 := by fun_prop
  have h₂ : ContinuousAt (fun x : ℝ => v*(R+x)^2*(1+x)) 0 := by fun_prop
  have hx := h₁.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp)
  have hy := h₂.eventually_lt (continuousAt_const (y := R*(R-1))) h₀
  have hz : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x := eventually_mem_nhdsWithin
  exact (hz.and ((hx.and hy).filter_mono nhdsWithin_le_nhds)).exists

theorem choose_k {M N : ℕ} (hM : 1 < M) (hN : 1 < N) (r : ℕ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ t : ℕ,
      (↑(2^r * (N^t * (M-1)^k) : ℕ) : ℝ) < δ * (↑(N^t * M^k : ℕ) : ℝ) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlt : (↑(M-1 : ℕ) : ℝ) / M < 1 := (div_lt_one hm).mpr (by
    exact_mod_cast (show M-1 < M by omega))
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
  have hp := he.eventually_lt_const (div_pos hd (pow_pos (by norm_num : (0 : ℝ) < 2) r))
  obtain ⟨k, hk, hpow⟩ := ((eventually_gt_atTop 0).and hp).exists
  refine ⟨k, hk, fun t => ?_⟩
  rw [div_pow] at hpow
  have hx := (div_lt_div_iff₀ (pow_pos hm k) (by positivity)).mp hpow
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linarith only [mul_lt_mul_of_pos_left hx (pow_pos hn t)]

theorem choose_t {N : ℕ} (hN : 1 < N) {δ A : ℝ} (hd : 0 < δ) (ha : 0 < A) :
    ∃ t : ℕ, 0 < t ∧ ∀ m : ℕ, 0 < m → (m : ℝ) ≤ A * (↑(N^t : ℕ) : ℝ) →
      Real.log m ≤ (1+δ) * Real.log (↑(N^t : ℕ) : ℝ) := by
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hp := mul_pos hd (Real.log_pos hn)
  obtain ⟨t, ht⟩ := exists_nat_gt (max 0 (Real.log A / (δ * Real.log N)))
  obtain ⟨ht₀, ht₁⟩ := max_lt_iff.mp ht
  refine ⟨t, Nat.cast_pos.mp ht₀, fun m hm hsize => ?_⟩
  have hx := Real.log_le_log (Nat.cast_pos.mpr hm) hsize
  rw [Nat.cast_pow, Real.log_mul ha.ne' (pow_pos (zero_lt_one.trans hn) t).ne',
    Real.log_pow] at hx
  rw [Nat.cast_pow, Real.log_pow]
  linarith only [hx, (div_lt_iff₀ hp).mp ht₁]

theorem amplification {v : ℝ} {r N M : ℕ} (hr : 3 ≤ r) (hN : 1 < N) (hM : 1 < M)
    (hv : 0 < v) (hv' : v < 1 - 1 / (r : ℝ)) :
    ∃ t k : ℕ, 0 < t ∧ 0 < k ∧
      (let B := N^t * M^k
       let E := 2^r * (N^t * (M-1)^k)
       2 * E * (N*M) < B ∧ ∀ (m : ℕ) (H : ℝ), r*B ≤ m → m ≤ r*B + E →
         ((r : ℝ) * (↑(r-1 : ℕ) : ℝ) * (B : ℝ) * (B : ℝ)) * Real.log (↑(N^t : ℕ) : ℝ) ≤
           (m : ℝ)^2 * H → v * Real.log (m : ℝ) < H) := by
  have hr₀ : 0 < r := by omega
  have hN₀ : 0 < N := by omega
  have hM₀ : 0 < M := by omega
  obtain ⟨δ, hd, hfreq, hratio⟩ := slack (Nat.cast_pos.mpr hr₀) hv' (↑(N*M : ℕ) : ℝ)
  obtain ⟨k, hk, hexcess⟩ := choose_k hM hN r hd
  obtain ⟨t, ht, hlog⟩ := choose_t hN hd
    (show 0 < ((r : ℝ)+δ) * (↑(M^k : ℕ) : ℝ) by positivity)
  let B := N^t * M^k
  let E := 2^r * (N^t * (M-1)^k)
  have hb : 0 < B := by unfold B; positivity
  have he : (E : ℝ) < δ * B := hexcess t
  refine ⟨t, k, ht, hk, ?_, ?_⟩
  · have hx : 2 * (E : ℝ) * (↑(N*M : ℕ) : ℝ) < B := by
      calc
        _ < 2 * (δ * (B : ℝ)) * (↑(N*M : ℕ) : ℝ) := by
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left he (by norm_num)) (by positivity)
        _ = (2 * δ * (↑(N*M : ℕ) : ℝ)) * B := by ring
        _ < 1 * (B : ℝ) := mul_lt_mul_of_pos_right hfreq (by positivity)
        _ = _ := one_mul _
    exact_mod_cast hx
  · intro m H hlow hhigh h
    have hm : 0 < m := (Nat.mul_pos hr₀ hb).trans_le hlow
    have hm' : (m : ℝ) ≤ ((r : ℝ)+δ) * B := by
      have hu : (m : ℝ) ≤ r * (B : ℝ) + E := by exact_mod_cast hhigh
      linarith only [hu, he]
    have hmlog := hlog m hm (by
      rw [mul_assoc, mul_comm (↑(M^k : ℕ) : ℝ), ← Nat.cast_mul]
      exact hm')
    have hnl : 0 < Real.log (↑(N^t : ℕ) : ℝ) := Real.log_pos
      (by exact_mod_cast Nat.one_lt_pow ht.ne' hN)
    have hml : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h
    apply (mul_lt_mul_iff_right₀ (pow_pos (Nat.cast_pos.mpr hm) 2)).mp
    calc
      _ ≤ (((r : ℝ)+δ)*B)^2 * (v * ((1+δ) * Real.log (↑(N^t : ℕ) : ℝ))) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hm' 2)
          (mul_le_mul_of_nonneg_left hmlog hv.le) (mul_nonneg hv.le hml) (sq_nonneg _)
      _ = (v * ((r : ℝ)+δ)^2 * (1+δ)) *
          ((B : ℝ)^2 * Real.log (↑(N^t : ℕ) : ℝ)) := by ring
      _ < ((r : ℝ) * (r-1 : ℝ)) * ((B : ℝ)^2 * Real.log (↑(N^t : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_right hratio (by positivity)
      _ = ((r : ℝ) * (r-1 : ℝ) * (B : ℝ) * (B : ℝ)) * Real.log (↑(N^t : ℕ) : ℝ) := by ring
      _ ≤ _ := h

end Capped
