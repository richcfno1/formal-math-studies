import Limits
import Mathlib.Tactic.LinearCombination

/-!
# An exact decomposition of the loss on a fixed ladder

The term at each cut has strictly positive coefficient. This accounts
for the entire loss from a nonoptimal probability distribution.
-/

open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}

def scale (b : ℝ) (r : ℕ → ℝ) (k : ℕ) :=
  ∏ i ∈ range k, factor b (r i)

def value (b P : ℝ) := b*P/(P-(1-b))

def charge (b : ℝ) (r w : ℕ → ℝ) (R : ℝ) (i : ℕ) :=
  (1-b)*b*scale b r i*(r i - 1)*(side b r w (i+1) - R)

def leakage (n : ℕ) (b : ℝ) (r w : ℕ → ℝ) (R : ℝ) :=
  b * scale b r n * (side b r w n - R) + ∑ i ∈ range n, charge b r w R i

theorem scale_step (b : ℝ) (r : ℕ → ℝ) (k : ℕ) :
    scale b r (k+1) = scale b r k * factor b (r k) := prod_range_succ _ k

theorem scale_ge (hb : Mix b) (hr : Ladder r) (k : ℕ) : 1 ≤ scale b r k :=
  by
    induction k with
    | zero => simp [scale]
    | succ k ih =>
      rw [scale_step]
      exact one_le_mul_of_one_le_of_one_le ih (factor_gt hb (hr k)).le

theorem scale_pos (hb : Mix b) (hr : Ladder r) (k : ℕ) : 0 < scale b r k :=
  zero_lt_one.trans_le (scale_ge hb hr k)

theorem denom_pos (hb : Mix b) {P : ℝ} (hP : 1 ≤ P) : 0 < P-(1-b) := by
  linarith only [hb.1,hP]

theorem value_identity (hb : Mix b) {P : ℝ} (hP : 1 ≤ P) :
    (P-(1-b))*value b P = b*P :=
  mul_div_cancel₀ _ (denom_pos hb hP).ne'

theorem value_pos (hb : Mix b) {P : ℝ} (hP : 1 ≤ P) : 0 < value b P :=
  div_pos (mul_pos hb.1 (zero_lt_one.trans_le hP)) (denom_pos hb hP)

theorem value_difference (hb : Mix b) {P Q : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    (P-(1-b))*(Q-(1-b))*(value b Q - value b P) = (1-b)*b*(P-Q) := by
  linear_combination (P-(1-b)) * value_identity hb hQ - (Q-(1-b)) * value_identity hb hP

theorem value_strict (hb : Mix b) {P Q : ℝ} (hQ : 1 ≤ Q) (h : Q < P) :
    value b P < value b Q := by
  have hP := hQ.trans h.le
  apply lt_of_sub_pos
  apply pos_of_mul_pos_right _ (mul_nonneg (denom_pos hb hP).le (denom_pos hb hQ).le)
  rw [value_difference hb hP hQ]
  exact mul_pos (mul_pos (sub_pos.mpr hb.2) hb.1) (sub_pos.mpr h)

theorem ledger (hr : Ladder r) (w : ℕ → ℝ) (b R : ℝ) (k : ℕ) :
    scale b r k * (R - b*mass w k + b*(side b r w k - R)) +
      ∑ i ∈ range k, charge b r w R i = (1-b)*R := by
  induction k with
  | zero => simp [side_zero, mass, scale]; ring
  | succ k ih =>
    rw [sum_range_succ, scale_step, mass_step]
    unfold charge at *
    have h := side_step hr b w k
    unfold factor at h ⊢
    linear_combination ih + (b * scale b r k) * h

theorem ledger_identity (hb : Mix b) (hr : Ladder r) (w : ℕ → ℝ) (R : ℝ) (n : ℕ) :
    (scale b r n-(1-b))*(value b (scale b r n) - R) =
      leakage n b r w R + b * scale b r n * (1 - mass w n) := by
  unfold leakage
  linear_combination value_identity hb (scale_ge hb hr n) - ledger hr w b R n

theorem charge_pos (hb : Mix b) (hr : Ladder r) (i : ℕ) :
    0 < (1-b)*b*scale b r i*(r i-1) :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr hb.2) hb.1) (scale_pos hb hr i)) (sub_pos.mpr (hr i))

theorem leakage_nonneg (hb : Mix b) (hr : Ladder r) (hn : 0 < n)
    (h : ∀ i < n, R ≤ side b r w (i+1)) :
    0 ≤ leakage n b r w R := by
  have hh (i) (hi : i ∈ range n) : 0 ≤ charge b r w R i :=
    mul_nonneg (charge_pos hb hr i).le (sub_nonneg.mpr (h i (mem_range.mp hi)))
  have he : R ≤ side b r w n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact h k (Nat.lt_succ_self _)
  exact add_nonneg (mul_nonneg (mul_pos hb.1 (scale_pos hb hr _)).le (sub_nonneg.mpr he))
    (sum_nonneg hh)

end Menu
