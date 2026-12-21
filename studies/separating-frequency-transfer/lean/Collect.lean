import SlopeDefs

namespace Slope
open Finset Filter Topology
variable {α I : Type} [DecidableEq α] [Fintype I]

theorem collect (P : I → Finset α) (U E : Finset α)
    (sub : ∀ i, P i ⊆ U) (cross : ∀ i j, i ≠ j → P i ∩ P j ⊆ E) :
    ∑ i, (P i).card ≤ U.card + Fintype.card I * E.card := by
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => P i \ E) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (cross i j ne (mem_inter.mpr
      ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩))
  have cover : univ.biUnion (fun i => P i \ E) ⊆ U := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact sub i (mem_sdiff.mp hi).1
  calc
    _ ≤ ∑ i, ((P i \ E).card + E.card) := by
      refine sum_le_sum fun i _ => ?_
      apply le_trans _ (card_union_le (P i \ E) E)
      exact card_le_card (by simp)
    _ ≤ _ := by
      rw [sum_add_distrib, ← card_biUnion dis, sum_const, smul_eq_mul, card_univ]
      exact Nat.add_le_add_right (card_le_card cover) _

theorem drop_tail {N K : ℕ} (lt : K < N) (A D : ℝ)
    (bound : ∀ s : ℕ, 0 < s → A * (N : ℝ)^s ≤ D * (K : ℝ)^s) : A ≤ 0 := by
  have pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have r : (K : ℝ) / N < 1 := (div_lt_one pos).mpr (by exact_mod_cast lt)
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) r).const_mul D
  rw [mul_zero] at t
  apply ge_of_tendsto t
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact bound s hs

end Slope
