import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Posted price menus

Ratios start at index zero. For n offers the nth price is the valuation
ceiling, not an offer. Slots may have zero probability. Values of the
sequences after the last relevant slot do not enter any payment.
-/

open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}

def Mix (b : ℝ) : Prop := 0 < b ∧ b < 1

def Ladder (r : ℕ → ℝ) : Prop := ∀ i, 1 < r i

def price (r : ℕ → ℝ) (k : ℕ) := ∏ i ∈ range k, r i

def mass (w : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, w i

def payment (r w : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, w i * price r i

def Feasible (n : ℕ) (V : ℝ) (r w : ℕ → ℝ) : Prop :=
  Ladder r ∧ price r n = V ∧ (∀ i < n, 0 ≤ w i) ∧ mass w n = 1

def reward (n : ℕ) (b : ℝ) (r w : ℕ → ℝ) (v : ℝ) :=
  ∑ i ∈ range n, if price r i ≤ v then w i * ((1-b)*price r i + b*v) else 0

def Guarantees (n : ℕ) (V b : ℝ) (r w : ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ v ∈ Set.Icc 1 V, R*v ≤ reward n b r w v

def quote (b : ℝ) (r w : ℕ → ℝ) (k : ℕ) (v : ℝ) :=
  (1-b)*payment r w k + b*mass w k*v

def side (b : ℝ) (r w : ℕ → ℝ) (k : ℕ) :=
  b*mass w k + (1-b)*payment r w k / price r k

theorem price_zero (r : ℕ → ℝ) : price r 0 = 1 := by simp [price]

theorem price_step (r : ℕ → ℝ) (k : ℕ) : price r (k+1) = price r k * r k :=
  prod_range_succ r k

theorem mass_step (w : ℕ → ℝ) (k : ℕ) : mass w (k+1) = mass w k + w k :=
  sum_range_succ w k

theorem payment_step (r w : ℕ → ℝ) (k : ℕ) :
    payment r w (k+1) = payment r w k + w k * price r k :=
  sum_range_succ _ k

theorem ratio_pos (hr : Ladder r) (i : ℕ) : 0 < r i :=
  zero_lt_one.trans (hr i)

theorem price_pos (hr : Ladder r) (i : ℕ) : 0 < price r i :=
  prod_pos fun j _ => ratio_pos hr j

theorem price_strict (hr : Ladder r) : StrictMono (price r) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [price_step]
  exact lt_mul_of_one_lt_right (price_pos hr k) (hr k)

theorem quote_side (hr : Ladder r) (b : ℝ) (w : ℕ → ℝ) (k : ℕ) :
    side b r w k * price r k = quote b r w k (price r k) := by
  rw [side, add_mul, div_mul_cancel₀ _ (price_pos hr k).ne', add_comm]
  rfl

theorem quote_interval (hr : Ladder r) (b : ℝ) (w : ℕ → ℝ) (hk : k < n)
    {v : ℝ} (hl : price r k ≤ v) (hu : v < price r (k+1) ∨ k+1 = n) :
    reward n b r w v = quote b r w (k+1) v := by
  have hm := price_strict hr
  unfold reward
  rw [← sum_range_add_sum_Ico _ hk]
  have hz : (∑ i ∈ Ico (k+1) n, if price r i ≤ v then
      w i * ((1-b)*price r i + b*v) else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨hil,hir⟩ := mem_Ico.mp hi
    rcases hu with hu|hu
    · simp [(hu.trans_le (hm.monotone hil)).not_ge]
    omega
  rw [hz, add_zero]
  unfold quote mass payment
  rw [mul_sum, mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [(hm.monotone (Nat.le_of_lt_succ (mem_range.mp hi))).trans hl, ↓reduceIte]
  ring

theorem interval_exists (hn : 0 < n) {v : ℝ} (hv : 1 ≤ v) :
    ∃ k < n, price r k ≤ v ∧ (v < price r (k+1) ∨ k+1 = n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : price r n ≤ v
    · exact ⟨n, Nat.lt_succ_self _, h, Or.inr rfl⟩
    have hn' : 0 < n := Nat.pos_of_ne_zero (by
      rintro rfl
      exact h (by rwa [price_zero]))
    obtain ⟨k,hk,hl,hu⟩ := ih hn'
    exact ⟨k,Nat.lt_succ_of_lt hk,hl,Or.inl (hu.elim id (fun he => he.symm ▸ lt_of_not_ge h))⟩

end Menu
