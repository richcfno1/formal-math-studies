import Approximation
import Rigidity

/-! The harmonic case has integer data, an attained optimum and a
piecewise quadratic comparison between consecutive indices. -/
namespace Approval
open Finset
noncomputable section

variable {r d k s : ℕ}

/-- Integer numerator and denominator after clearing the harmonic marginal. -/
def top (k s : ℕ) : ℕ := k + s*s
def base (r d s : ℕ) : ℕ := d + r + s*(d + min r s)

theorem base_pos (hd : 0 < d) (r s : ℕ) : 0 < base r d s := by
  unfold base
  omega

theorem harmonic_piece (hd : 0 < d) (r s : ℕ) :
    piece harm r d s = (top (d+r) s : ℝ) / base r d s := by
  have ht : 0 < (s : ℝ) + 1 := by positivity
  have hb : 0 < (base r d s : ℝ) := Nat.cast_pos.mpr (base_pos hd _ _)
  rw [piece, div_eq_div_iff (den_pos hd _ _ (harm_regular.2.1 _)).ne' hb.ne']
  simp only [num, den, harm, top, base, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

theorem harmonic_attained (hd : 0 < d) (hs : s ≤ d + r) :
    piece harm r d s ∈ ratios harm r d := by
  refine piece_attained harm_regular hd hs (Nat.succ_pos s) (t := 1) ?_
  rw [harm, Nat.cast_one, Nat.cast_succ]
  field_simp

theorem harmonic_exact (r : ℕ) (hd : 0 < d) :
    IsLeast (ratios harm r d) (profile harm r d) := by
  obtain ⟨s,hs,he⟩ := profile_attained harm r d
  exact ⟨he ▸ harmonic_attained hd hs, fun _ hv => ratios_bound harm_regular hd hv⟩

theorem harmonic_nontrivial (hd : 0 < d) (hk : 2 ≤ d+r) : profile harm r d < 1 := by
  refine (profile_le harm (show 1 ≤ d+r by omega)).trans_lt ?_
  rw [harmonic_piece hd, div_lt_iff₀ (Nat.cast_pos.mpr (base_pos hd r 1)), one_mul]
  apply Nat.cast_lt.mpr
  unfold top base
  simp only [one_mul]
  omega

def cutoff (r s : ℕ) : ℕ :=
  if s < r then s*(s+1) else s*s + 3*s + 1

theorem cutoff_strict (r : ℕ) : StrictMono (cutoff r) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold cutoff
  split_ifs <;> nlinarith

theorem step_test (hd : 0 < d) (r s : ℕ) :
    (piece harm r d (s+1) ≤ piece harm r d s ↔ cutoff r s ≤ d+r) ∧
    (piece harm r d s ≤ piece harm r d (s+1) ↔ d+r ≤ cutoff r s) := by
  have h1 : (0 : ℝ) < base r d s := Nat.cast_pos.mpr (base_pos hd _ _)
  have h2 : (0 : ℝ) < base r d (s+1) := Nat.cast_pos.mpr (base_pos hd _ _)
  rw [harmonic_piece hd, harmonic_piece hd, div_le_div_iff₀ h2 h1, div_le_div_iff₀ h1 h2]
  let f : ℝ := if s < r then d else d + (r : ℝ)
  have hf : 0 < f := by
    unfold f
    split <;> positivity
  have h : (top (d+r) (s+1) : ℝ) * base r d s - top (d+r) s * base r d (s+1) =
      f * ((cutoff r s : ℝ) - (d + r : ℕ)) := by
    unfold f cutoff top base
    by_cases h : s < r
    · simp only [h, ite_true, min_eq_right h.le, min_eq_right (Nat.succ_le_of_lt h),
        Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
      ring
    · have h' := le_of_not_gt h
      simp only [h, ite_false, min_eq_left h', min_eq_left (h'.trans (Nat.le_succ _)),
        Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      ring
  constructor
  · rw [← sub_nonpos, h, ← mul_zero f, mul_le_mul_iff_right₀ hf, sub_nonpos, Nat.cast_le]
  · rw [← sub_nonneg, h, mul_nonneg_iff_of_pos_left hf, sub_nonneg, Nat.cast_le]

end
end Approval
