import Exchanges
import Profile

/-! A nonnegative certificate for a single ballot. -/
namespace Approval
open Finset
noncomputable section
variable {a : ℕ → ℝ} {r d s x y z : ℕ} {q : ℝ}

/-- The first term vanishes for voters with zero or one current approvals.
The third term measures missing approvals in the common part. -/
def residual (a : ℕ → ℝ) (r d : ℕ) (q : ℝ) (s y z : ℕ) : ℝ :=
  (d - z : ℝ) * ((s : ℝ) - q * y) * (1 - a (s - 1)) +
  z * (num r d s (a s) - q * den r d s (a s)) +
  z * q * (1 - a s) * ((min r s : ℕ) - (y : ℝ))

theorem decompose (a : ℕ → ℝ) (r d x y z : ℕ) (q : ℝ) :
    residual a r d q (x+y) y z =
    d * (((x+y : ℕ) : ℝ) - q * (z + y : ℝ)) +
      charge a (x+y) z d d x + (1 - q) * charge a (x+y) z d r y := by
  unfold residual num den charge
  rw [Nat.cast_add]
  ring

theorem residual_parts (ha : Regular a) (hd : 0 < d) (hq : 0 ≤ q)
    (hc : q ≤ profile a r d) (hs : s ≤ d+r) (hy : y ≤ min r s) (hz : z ≤ d) :
    0 ≤ (d - z : ℝ) * ((s : ℝ) - q * y) * (1 - a (s - 1)) ∧
    0 ≤ z * (num r d s (a s) - q * den r d s (a s)) ∧
    0 ≤ z * q * (1 - a s) * ((min r s : ℕ) - (y : ℝ)) := by
  have hq' := hc.trans (profile_le_one ha hd _)
  have he : q * y ≤ (s : ℝ) :=
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hq').trans
      (Nat.cast_le.mpr (le_trans hy (min_le_right _ _)))
  exact ⟨mul_nonneg (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hz))
    (sub_nonneg.mpr he)) (sub_nonneg.mpr (ha.le_one _)),
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((admissible ha hd).mp hc _ hs)),
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq)
      (sub_nonneg.mpr (ha.le_one _))) (sub_nonneg.mpr (Nat.cast_le.mpr hy))⟩

theorem residual_nonneg (ha : Regular a) (hd : 0 < d) (hq : 0 ≤ q)
    (hc : q ≤ profile a r d) (hs : s ≤ d+r) (hy : y ≤ min r s) (hz : z ≤ d) :
    0 ≤ residual a r d q s y z := by
  obtain ⟨h1,h2,h3⟩ := residual_parts ha hd hq hc hs hy hz
  exact add_nonneg (add_nonneg h1 h2) h3

/-- The three zero tests classify every voter, including plateaus in
the marginal sequence and approvals of only a fraction of the new names. -/
def ExactBallot (a : ℕ → ℝ) (r d s y z : ℕ) : Prop :=
  (z = d ∨ s = 0 ∨ a (s - 1) = 1) ∧
  (z = 0 ∨ piece a r d s = profile a r d) ∧
  (z = 0 ∨ a s = 1 ∨ y = min r s)

theorem residual_zero (ha : Regular a) (hd : 0 < d) (ht : profile a r d < 1)
    (hs : s ≤ d+r) (hy : y ≤ min r s) (hz : z ≤ d) :
    residual a r d (profile a r d) s y z = 0 ↔ ExactBallot a r d s y z := by
  let b := profile a r d
  have hb : 0 < b := profile_pos ha hd _
  have hdec : ((s : ℝ) - b * y = 0) ↔ s = 0 := by
    constructor
    · intro h
      by_contra hn
      have hlt : b * y < (s : ℝ) := calc
        _ ≤ b * s := mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (le_trans hy (min_le_right _ _))) hb.le
        _ < _ := mul_lt_of_lt_one_left (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) ht
      exact (sub_pos.mpr hlt).ne' h
    · intro he
      have : y = 0 := by omega
      simp [he, this]
  have hmid : (num r d s (a s) - b * den r d s (a s) = 0) ↔ piece a r d s = b := by
    rw [sub_eq_zero, piece, div_eq_iff (den_pos hd _ _ (ha.2.1 _)).ne']
  obtain ⟨h1,h2,h3⟩ := residual_parts ha hd hb.le le_rfl hs hy hz
  rw [residual, add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3,
    add_eq_zero_iff_of_nonneg h1 h2, ExactBallot]
  have hv : b ≠ 0 := hb.ne'
  simp only [mul_eq_zero, hdec, hmid, Nat.cast_eq_zero, hv, false_or, or_assoc, and_assoc]
  rw [sub_eq_zero, Nat.cast_inj, eq_comm (a := d), sub_eq_zero, eq_comm (a := (1 : ℝ)),
    sub_eq_zero, eq_comm (a := (1 : ℝ)), sub_eq_zero, Nat.cast_inj, eq_comm (a := min r s)]

end
end Approval
