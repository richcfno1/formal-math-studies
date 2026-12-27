import Odds

/-! Keep the dependence on the number of vertices lost by each redirect. -/
namespace Kemeny
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ}

/-- Number of vertices on the remaining cycle after choosing edge i → j. -/
def retained (f : V → V) (i j : V) : ℝ := (roots (change f i j)).card

/-- A bound at the level of individual directed edges. -/
theorem weighted_stability (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1) :
    ∃ f ∈ supported P, ∑ i, ∑ j ∈ univ.erase (f i),
      P i j / P i (f i) * retained f i j * (Fintype.card V - retained f i j - excess P) ≤
        Fintype.card V * excess P := by
  obtain ⟨f,hf,he⟩ := select_tour hp hd hx
  refine ⟨f,hf,le_of_mul_le_mul_left (le_trans (le_of_eq ?_) he) (mem_supported.mp hf).2⟩
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [wt_change hp hf, cost, pairs_eq ⟨i, change_root (mem_supported.mp hf).1 i j⟩, retained]
  ring

/-- A quantitative remainder for all edges except tour edges and single bypasses. -/
def otherOdds (P : V → V → ℝ) (f : V → V) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase (f i), if j = f (f i) then 0 else P i j / P i (f i)

theorem refined_stability (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1) :
    ∃ f ∈ supported P, odds P f * price (Fintype.card V) (excess P) +
      otherOdds P f * excess P ≤ Fintype.card V * excess P := by
  obtain ⟨f,hf,he⟩ := select_tour hp hd hx
  have hft := (mem_supported.mp hf).1
  have h0 := excess_nonneg hp hd
  refine ⟨f,hf,le_of_mul_le_mul_left (le_trans ?_ he) (mem_supported.mp hf).2⟩
  rw [mul_add, baseline hp hf, otherOdds]
  simp only [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  have hne := (mem_erase.mp hj).1
  by_cases h : j = f (f i)
  · rw [ite_eq_left h, zero_mul, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (redirect_min hft i j hne h0) (wt_nonneg hp _)
  rw [ite_eq_right h, ← mul_assoc (wt P f), ← wt_change hp hf, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg hp _)
  obtain ⟨hr,hlt⟩ := change_bounds hft i j hne
  have ha : (1 : ℝ) ≤ (roots (change f i j)).card := by exact_mod_cast hr
  have hb : ((roots (change f i j)).card : ℝ) + 2 ≤ Fintype.card V := by
    have hh : (roots (change f i j)).card + 1 ≠ Fintype.card V :=
      fun e => h (change_only_bypass hft hne e)
    exact_mod_cast (show (roots (change f i j)).card + 2 ≤ Fintype.card V by omega)
  rw [redirect_cost hft i j]
  apply add_le_add_right
  nlinarith

end
end Kemeny
