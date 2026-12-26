import ForestPassage
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Random-target tail sums

The survival probability at time `n` is the mass of paths which avoid the
target at times `0, …, n`. We bound every truncated tail sum by the finite
solution to the first-step equations. The limit solves the same equations,
so uniqueness identifies it exactly.
-/

namespace Kemeny
open Finset
variable {V : Type} [Fintype V] {P H : V → V → ℝ}

theorem passage_nonneg (hp : Law P) (h : Passage P H) (i j : V) : 0 ≤ H i j := by
  obtain ⟨m, _, hm⟩ := exists_min_image univ (fun k => H k j) ⟨i, mem_univ _⟩
  refine le_trans ?_ (hm i (mem_univ _))
  by_cases e : m = j
  · subst m; exact (h.1 j).ge
  have hh : H m j ≤ ∑ k, P m k * H k j := by
    calc
      _ = ∑ k, P m k * H m j := by rw [← Finset.sum_mul, hp.2, one_mul]
      _ ≤ _ := sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hm k hk) (hp.1 m k)
  linarith [h.2 m j e]

variable [DecidableEq V]

/-- Probability of avoiding `j` from time zero through time `n` starting at `i`. -/
noncomputable def survival (P : V → V → ℝ) (j : V) : ℕ → V → ℝ
  | 0, i => if i = j then 0 else 1
  | n + 1, i => if i = j then 0 else ∑ k, P i k * survival P j n k

theorem survival_diag (P : V → V → ℝ) (j : V) (n : ℕ) : survival P j n j = 0 := by
  cases n <;> simp [survival]

theorem survival_bounds (hp : Law P) (i j : V) (n : ℕ) :
    0 ≤ survival P j n i ∧ survival P j n i ≤ 1 := by
  induction n generalizing i with
  | zero => simp [survival]; split <;> simp
  | succ n ih =>
    rw [survival]
    split
    · simp
    refine ⟨sum_nonneg fun k _ => mul_nonneg (hp.1 i k) (ih k).1, ?_⟩
    calc
      _ ≤ ∑ k, P i k * 1 := sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (ih k).2 (hp.1 i k)
      _ = 1 := by simp [hp.2]

theorem truncated_le (hp : Law P) (h : Passage P H) (i j : V) (n : ℕ) :
    ∑ m ∈ range n, survival P j m i ≤ H i j := by
  induction n generalizing i with
  | zero => simpa using passage_nonneg hp h i j
  | succ n ih =>
    by_cases e : i = j
    · subst i; simp [survival_diag, h.1]
    rw [sum_range_succ', h.2 i j e]
    simp only [survival, ite_eq_right e]
    rw [Finset.sum_comm, add_comm]
    apply add_le_add_right
    refine sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ih k) (hp.1 i k)

theorem survival_summable (hp : Law P) (hi : Irreducible P) (i j : V) :
    Summable (fun n => survival P j n i) := by
  have : Nonempty V := ⟨i⟩
  obtain ⟨v, hv⟩ := exists_stationary hp hi
  exact summable_of_sum_range_le (fun n => (survival_bounds hp i j n).1)
    (truncated_le hp (meanTimes_passage hp hi hv) i j)

theorem survival_passage (hp : Law P) (hi : Irreducible P) :
    Passage P (fun i j => ∑' n, survival P j n i) := by
  refine ⟨fun j => by simp [survival_diag], ?_⟩
  intro i j hij
  dsimp only
  rw [(survival_summable hp hi i j).tsum_eq_zero_add]
  simp only [survival, ite_eq_right hij]
  congr 1
  exact (hasSum_sum (s := univ) fun k _ =>
    (survival_summable hp hi k j).hasSum.mul_left (P i k)).tsum_eq

theorem survival_hasSum (hp : Law P) (hi : Irreducible P) (h : Passage P H) (i j : V) :
    HasSum (fun n => survival P j n i) (H i j) := by
  rw [passage_unique hp hi h (survival_passage hp hi)]
  exact (survival_summable hp hi i j).hasSum

/-- The expected hitting time of a random stationary target, expressed
directly by summing its tail probabilities over all nonnegative times. -/
theorem random_target (hp : Law P) (hi : Irreducible P) {v : V → ℝ}
    (hv : Stationary P v) (i : V) :
    HasSum (fun n => ∑ j, v j * survival P j n i) (constant P) := by
  rw [← passage_average hp hi hv (survival_passage hp hi) i]
  exact hasSum_sum (s := univ) fun j _ =>
    (survival_summable hp hi i j).hasSum.mul_left (v j)

end Kemeny
