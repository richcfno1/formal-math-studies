import Barrier

noncomputable section
namespace Up
open Polynomial Finset

variable {r d : ℕ} {x : ℝ}

theorem height_step (r d : ℕ) :
    height r (d+1) ≤ height r d * (d+2) := by
  rw [height,height,Nat.factorial_succ]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) d.factorial)]

theorem height_strict (h : 0 < r) (d : ℕ) :
    height r (d+1) < height r d * (d+2) := by
  rw [height,height,Nat.factorial_succ]
  push_cast
  have t : (0:ℝ) < r := by exact_mod_cast h
  have g : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos _
  nlinarith [mul_pos t g]

theorem propagate (e : x+1 ≤ r) (t : height r d ≤ hill r d x) :
    height r (d+1) ≤ hill r (d+1) x := by
  rw [step]
  exact (height_step r d).trans
    (mul_le_mul t (by linarith) (by positivity) ((height_pos _ _).le.trans t))

theorem middle (h : 10 ≤ d) : height 2 d < hill 2 d (1/2) := by
  induction d,h using Nat.le_induction with
  | base => norm_num [hill,height,prod_range_succ,Nat.factorial]
  | succ d _ ih =>
    have e := propagate (x := 1/2) (r := 2) (by norm_num) ih.le
    rw [step]
    apply lt_of_le_of_lt (height_step _ _)
    exact mul_lt_mul ih (by norm_num; linarith) (by positivity) ((height_pos _ _).trans ih).le

theorem ridge (hr : 3 ≤ r) (hd : 2 ≤ d) (x : ℝ) (g : x = 1 ∨ x = r-1) :
    height r d ≤ hill r d x ∧ (height r d = hill r d x → r = 3 ∧ d = 2) := by
  have u : (3:ℝ) ≤ r := by exact_mod_cast hr
  induction d,hd using Nat.le_induction with
  | base =>
    rcases g with rfl|rfl
    all_goals
      norm_num [hill,height,prod_range_succ,Nat.factorial]
      constructor
      · nlinarith
      intro e
      by_contra! t
      have a : (4:ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
      nlinarith
  | succ d _ ih =>
    have v : x+1 ≤ r := by rcases g with rfl|rfl <;> linarith
    have t := ih.1
    have w : height r (d+1) < hill r (d+1) x := by
      rw [step]
      exact (height_strict (show 0 < r by omega) d).trans_le
        (mul_le_mul t (by linarith) (by positivity) ((height_pos _ _).le.trans t))
    exact ⟨w.le, fun h => (w.ne h).elim⟩

theorem negative_unit (r d : ℕ) (hd : 1 ≤ d) :
    height r d ≤ -hill r d (-1) ∧
      (height r d = -hill r d (-1) ↔ r = 0 ∨ d = 1) := by
  induction d,hd using Nat.le_induction with
  | base => norm_num [height,hill]
  | succ d h ih =>
    rw [step,← neg_mul]
    have t := ih.1
    have u : height r (d+1) ≤ -hill r d (-1) * (r+1+(d:ℝ)- -1) :=
      (height_step r d).trans
        (mul_le_mul t (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by positivity)
          ((height_pos _ _).le.trans t))
    refine ⟨u, ?_, ?_⟩
    · intro e
      by_cases hr : 0 < r
      · have y := (height_strict hr d).trans_le
          (mul_le_mul t (show (d:ℝ)+2 ≤ r+1+d- -1 by linarith [Nat.cast_nonneg (α := ℝ) r])
            (by positivity) ((height_pos _ _).le.trans t))
        exact (y.ne e).elim
      omega
    · intro e
      have : r = 0 := by omega
      subst r
      rw [← ih.2.mpr (Or.inl rfl),height,height,Nat.factorial_succ]
      push_cast
      ring
end Up
