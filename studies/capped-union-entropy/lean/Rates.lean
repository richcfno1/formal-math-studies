import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy and marginal estimates

The singleton layers contain r blocks of size 2^L each. The other layers
contribute at most one more block in total. We compare the lower bound
from distinct singleton layers with the logarithm of the whole family size.
-/

namespace Capped

theorem log_size {r L m : ℕ} (hL : r^2 ≤ L) (hm : m ≤ (r+1)*2^L)
    (hp : 0 < m) :
    (r : ℝ) * Real.log m ≤ ((r : ℝ) + 1) * L * Real.log 2 := by
  have hm₂ : m ≤ 2^(r+L) := by
    rw [pow_add]
    exact hm.trans (Nat.mul_le_mul_right _ (Nat.succ_le_iff.mpr Nat.lt_two_pow_self))
  have hl := Real.log_le_log (show (0 : ℝ) < m from Nat.cast_pos.mpr hp)
    (show (m : ℝ) ≤ 2^(r+L) by exact_mod_cast hm₂)
  rw [Real.log_pow, Nat.cast_add] at hl
  calc
    _ ≤ (r : ℝ) * ((r + (L : ℝ)) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r)
    _ = (r * ((r : ℝ) + L)) * Real.log 2 := (mul_assoc _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
      linarith only [show (r : ℝ)^2 ≤ L by exact_mod_cast hL]

theorem compare_rate {R L D N M x a : ℝ}
    (hr : 4 ≤ R) (hL : 0 ≤ L) (hD : 0 ≤ D) (hm : 0 < M)
    (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hcount : (R-1)*D = (R-2)*L) (hsize : M ≤ (R+1)*N)
    (hlog : R*x ≤ (R+1)*L*a) :
    M^2 * ((1 - 5/R)*x) ≤ (R*(R-1)*N*N)*(D*a) := by
  have hr₀ : 0 < R := by linarith
  have hn : 0 < N := pos_of_mul_pos_right (hm.trans_le hsize) (by positivity)
  have hr₁ : 0 ≤ R-1 := by linarith
  by_cases h₅ : 5 ≤ R
  · have hp : (R-5) * (R+1)^3 ≤ R^3 * (R-2) := by
      linarith only [hr₀, sq_nonneg R]
    have hm₂ : M^2 ≤ (R+1)^2 * N^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hm.le hsize 2
    apply (mul_le_mul_iff_left₀ (pow_pos hr₀ 2)).mp
    calc
      _ = (M^2 * (R-5)) * (R*x) := by field_simp
      _ ≤ ((R+1)^2 * N^2 * (R-5)) * ((R+1)*L*a) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hm₂ (sub_nonneg.mpr h₅)) hlog
          (mul_nonneg hr₀.le hx) (mul_nonneg (by positivity) (sub_nonneg.mpr h₅))
      _ = ((R-5) * (R+1)^3) * (N^2*L*a) := by ring
      _ ≤ (R^3 * (R-2)) * (N^2*L*a) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = R^3 * N^2 * ((R-2)*L) * a := by ring
      _ = _ := by rw [← hcount]; ring
  · have h₀ : 1 - 5/R ≤ 0 := sub_nonpos.mpr ((one_le_div hr₀).mpr (le_of_not_ge h₅))
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg M)
      (mul_nonpos_of_nonpos_of_nonneg h₀ hx)).trans (by positivity)

theorem rate {r L D m : ℕ} (hr : 4 ≤ r) (hL : r^2 ≤ L)
    (hD : (r-1)*D = (r-2)*L) (hm : m ≤ (r+1)*2^L) (hm' : 1 < m)
    {H : ℝ} (h : ((r : ℝ) * (r-1 : ℕ) * (↑(2^L : ℕ) : ℝ) * (↑(2^L : ℕ) : ℝ)) *
      Real.log (↑(2^D : ℕ) : ℝ) ≤ (m : ℝ)^2 * H) :
    (1 - 5 / (r : ℝ)) * Real.log (m : ℝ) ≤ H := by
  have hp : 0 < m := by omega
  have h₁ : 1 ≤ r := by omega
  have h₂ : 2 ≤ r := by omega
  have hc : ((r : ℝ)-1)*D = ((r : ℝ)-2)*L := by
    have hc' := congrArg (Nat.cast : ℕ → ℝ) hD
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h₁, Nat.cast_sub h₂] at hc'
    norm_num at hc'
    exact hc'
  have hs : (m : ℝ) ≤ ((r : ℝ)+1)*(↑(2^L : ℕ) : ℝ) := by exact_mod_cast hm
  have hlog : Real.log (↑(2^D : ℕ) : ℝ) = D * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [Nat.cast_sub h₁, Nat.cast_one, hlog] at h
  apply (mul_le_mul_iff_right₀ (pow_pos (show (0 : ℝ) < m from Nat.cast_pos.mpr hp) 2)).mp
  exact (compare_rate (by exact_mod_cast hr) (Nat.cast_nonneg L) (Nat.cast_nonneg D)
    (Nat.cast_pos.mpr hp) (Real.log_nonneg (by exact_mod_cast hm'.le))
    (Real.log_nonneg (by norm_num)) hc hs (log_size hL hm hp)).trans h

theorem choose_size {u v : ℝ} (hu : 1/2 < u) (hv : v < 1) :
    ∃ s : ℕ, 2 ≤ s ∧ ((s : ℝ)+2)/(2*s) < u ∧ v < 1-5/(↑(2*s : ℕ) : ℝ) := by
  obtain ⟨s, hs⟩ := exists_nat_gt (max 2 (max (1/(u-1/2)) (5/(2*(1-v)))))
  obtain ⟨h₂, hmax⟩ := max_lt_iff.mp hs
  obtain ⟨hu', hv'⟩ := max_lt_iff.mp hmax
  have hp : 0 < 2 * (s : ℝ) := by linarith
  refine ⟨s, by exact_mod_cast h₂.le, (div_lt_iff₀ hp).mpr ?_, ?_⟩
  · linarith only [(div_lt_iff₀ (sub_pos.mpr hu)).mp hu']
  · rw [Nat.cast_mul, Nat.cast_ofNat, lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt]
    apply (div_lt_iff₀ hp).mpr
    linarith only [(div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hv))).mp hv']

end Capped
