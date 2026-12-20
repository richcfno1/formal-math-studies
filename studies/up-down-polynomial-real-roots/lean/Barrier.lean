import Hill

noncomputable section
namespace Up
open Polynomial Finset

variable {r d : ℕ} {x y : ℝ}
open Real

theorem hill_bound (d : ℕ) (p : 0 < x) (q : x < r+(1:ℝ)) (e : (r:ℝ) ≤ x) :
    hill r d x ≤ x * d.factorial := by
  rw [hill,← prod_range_add_one_eq_factorial,Nat.cast_prod]
  apply mul_le_mul_of_nonneg_left _ p.le
  refine prod_le_prod₀ (fun i _ => (factor q i).le) ?_
  intro i _
  push_cast
  linarith

theorem hill_bound' (d : ℕ) (p : 0 < x) (q : x < r+(1:ℝ)) (e : (r:ℝ) ≤ x+1) :
    hill r d x ≤ x * (d+1).factorial := by
  rw [hill,← prod_range_add_one_eq_factorial,prod_range_succ',zero_add,Nat.cast_mul,
    Nat.cast_one,mul_one,Nat.cast_prod]
  apply mul_le_mul_of_nonneg_left _ p.le
  refine prod_le_prod₀ (fun i _ => (factor q i).le) ?_
  intro i _
  push_cast
  linarith

theorem right_edge (d : ℕ) (p : 0 < x) (q : x < r+(1:ℝ)) (e : (r:ℝ) ≤ x) :
    hill r d x < height r d := by
  apply lt_of_le_of_lt (hill_bound d p q e)
  apply mul_lt_mul_of_pos_right
  · linarith [Nat.cast_nonneg (α := ℝ) d]
  exact_mod_cast Nat.factorial_pos _

theorem first_edge (d : ℕ) (p : 0 < x) (q : x < r+(1:ℝ)) (e : (r:ℝ) ≤ x+1)
    (l : x ≤ 1) (g : 0 < r) : hill r d x < height r d := by
  apply lt_of_le_of_lt (hill_bound' d p q e)
  rw [Nat.factorial_succ,height,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_assoc]
  apply mul_lt_mul_of_pos_right
  · have h : (0:ℝ) < r := by exact_mod_cast g
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  exact_mod_cast Nat.factorial_pos _

theorem low (hr : r ≤ 1) (d : ℕ) (p : 0 < x) (q : x < r+(1:ℝ)) :
    hill r d x < height r d := by
  have h : (r:ℝ) ≤ 1 := by exact_mod_cast hr
  by_cases e : (r:ℝ) ≤ x
  · exact right_edge d p q e
  exact first_edge d p q (by linarith) (by linarith) (by exact_mod_cast (show (0:ℝ) < r by linarith))

theorem barrier (py : 0 < y) (hy : y < r+(1 : ℝ)) (px : 0 < x) (hx : x < r+(1 : ℝ))
    (c : (x-y) * slope r d y < 1 - hill r d y / height r d)
    (l : hill r d y < height r d) : hill r d x < height r d := by
  by_cases h : x = y
  · rwa [h]
  by_contra! g
  have a := height_pos r d
  have b := positive hy py d
  have t := (tangent d px hx py hy h).trans c
  have v := one_sub_inv_le_log_of_pos (div_pos a b)
  rw [log_div a.ne' b.ne',inv_div] at v
  linarith [log_le_log a g]

set_option maxHeartbeats 1000000 in
theorem small (p : 0 < x) (q : x < 2+(1:ℝ)) (d : ℕ) (g : Even d)
    (t : 0 < d) (l : d < 10) : hill 2 d x < height 2 d := by
  obtain ⟨u,h⟩ := g
  have e : d = 2 ∨ d = 4 ∨ d = 6 ∨ d = 8 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · apply barrier (y := 1) (by norm_num) (by norm_num) p (by simpa using q)
    all_goals norm_num [slope,hill,height,prod_range_succ,sum_range_succ,Nat.factorial]
    linarith
  · apply barrier (y := 1) (by norm_num) (by norm_num) p (by simpa using q)
    all_goals norm_num [slope,hill,height,prod_range_succ,sum_range_succ,Nat.factorial]
    linarith
  · apply barrier (y := 3/4) (by norm_num) (by norm_num) p (by simpa using q)
    all_goals norm_num [slope,hill,height,prod_range_succ,sum_range_succ,Nat.factorial]
    linarith
  · apply barrier (y := 61/100) (by norm_num) (by norm_num) p (by simpa using q)
    all_goals norm_num [slope,hill,height,prod_range_succ,sum_range_succ,Nat.factorial]
    linarith
end Up
