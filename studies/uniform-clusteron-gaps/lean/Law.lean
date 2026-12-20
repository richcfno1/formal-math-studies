import Final
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Prod

open Finset
namespace Clusteron
noncomputable section

open scoped Classical

/-- Joint hitting probabilities indexed by the negative of the first
room and the number of occupants before the double gap. -/
def law (n : ℕ) (h : State) (d r : ℕ) : ℚ :=
  if _hv : Valid n h then
    if choices n h = ∅ then
      if d = depth h then (if r = cut n h then 1 else 0) else 0
    else
      (∑ k ∈ (choices n h).attach, law n (move h k.val) d r) / (choices n h).card
  else 0
termination_by score n h n
decreasing_by exact termination _hv k.property

def chance (n : ℕ) (h : State) (r : ℕ) :=
  ∑ d ∈ Ico 1 n, law n h d r

theorem law_final {n : ℕ} {h : State} (v : Valid n h) (e : choices n h = ∅) (d r : ℕ) :
    law n h d r =
      if d = depth h then (if r = cut n h then 1 else 0) else 0 := by
  rw [law,dite_eq_left v,ite_eq_left e]

theorem law_step {n : ℕ} {h : State} (v : Valid n h) (e : choices n h ≠ ∅) (d r : ℕ) :
    law n h d r =
      (∑ k ∈ choices n h, law n (move h k) d r) / (choices n h).card := by
  rw [law,dite_eq_left v,ite_eq_right e]
  congr 1
  exact sum_attach _ (fun k => law n (move h k) d r)

theorem chance_final {n r : ℕ} {h : State} (v : Valid n h) (e : choices n h = ∅)
    (hr : r ∈ Ico 1 n) :
    chance n h r = if Shadow n h r then 1 else 0 := by
  unfold chance
  simp_rw [law_final v e]
  have hd := (terminal_shape v e).1
  rw [sum_ite_eq',ite_eq_left hd]
  simp only [shadow_iff v e hr,eq_comm]

theorem chance_step {n : ℕ} {h : State} (v : Valid n h) (e : choices n h ≠ ∅) (r : ℕ) :
    chance n h r =
      (∑ k ∈ choices n h, chance n (move h k) r) / (choices n h).card := by
  unfold chance
  simp_rw [law_step v e]
  rw [← sum_div,sum_comm]

theorem valid_induction {n : ℕ} {P : State → Prop}
    (done : ∀ h, Valid n h → choices n h = ∅ → P h)
    (step : ∀ h, Valid n h → choices n h ≠ ∅ →
      (∀ k ∈ choices n h, P (move h k)) → P h)
    (h : State) (v : Valid n h) : P h := by
  generalize he : score n h n = m
  induction m using Nat.strong_induction_on generalizing h with
  | ind m ih =>
    by_cases e : choices n h = ∅
    · exact done _ v e
    refine step _ v e (fun k hk => ?_)
    exact ih _ (he ▸ termination v hk) _ (valid_move v hk) rfl

theorem chance_nonneg {n : ℕ} {h : State} (v : Valid n h)
    {r : ℕ} (hr : r ∈ Ico 1 n) : 0 ≤ chance n h r := by
  refine valid_induction (P := fun h => 0 ≤ chance n h r) ?_ ?_ h v
  · intro h v e
    rw [chance_final v e hr]
    split <;> simp
  · intro h v e ih
    rw [chance_step v e]
    exact div_nonneg (sum_nonneg ih) (Nat.cast_nonneg _)

theorem chance_total {n : ℕ} {h : State} (v : Valid n h) :
    ∑ r ∈ Ico 1 n, chance n h r = 1 := by
  refine valid_induction (P := fun h => ∑ r ∈ Ico 1 n, chance n h r = 1) ?_ ?_ h v
  · intro h v e
    simp_rw [chance,law_final v e]
    have H := terminal_shape v e
    simp [sum_ite_eq',H.1,H.2.1]
  · intro h v e ih
    simp_rw [chance_step v e]
    rw [← sum_div,sum_comm]
    have H : (choices n h).card ≠ 0 := card_ne_zero.mpr (ne_empty_iff_nonempty.mp e)
    rw [sum_congr rfl ih]
    simp [H]

theorem chance_unique {n r : ℕ} (hr : r ∈ Ico 1 n) (p : State → ℚ)
    (done : ∀ h, Valid n h → choices n h = ∅ →
      p h = if Shadow n h r then 1 else 0)
    (step : ∀ h, Valid n h → choices n h ≠ ∅ →
      p h = (∑ k ∈ choices n h, p (move h k)) / (choices n h).card)
    {h : State} (v : Valid n h) : p h = chance n h r := by
  refine valid_induction (P := fun h => p h = chance n h r) ?_ ?_ h v
  · intro h v e
    rw [chance_final v e hr,done _ v e]
  · intro h v e ih
    rw [step _ v e,chance_step v e,sum_congr rfl ih]

end
end Clusteron
