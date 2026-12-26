import Dropout
/-! Regression tests with explicit finite prices and a stochastic example. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

theorem instant_two : Critical 1 (loss (fixedLag 0)) (3/2) := by
  have he : limitRatio 1 = 3/2 := by norm_num [limitRatio]
  exact he ▸ immediate (by decide : 0 < 1)

theorem tie_three : Critical 2 (loss (fixedLag 1)) (3/2) ∧
    Tie 2 (loss (fixedLag 1)) (3/2) 0 ∧ 0 < price 2 (loss (fixedLag 1)) (3/2) 1 := by
  let L := loss (fixedLag 1)
  let y := fun i : ℕ => if i = 2 then (1:ℝ)/2 else if i = 1 then 1/4 else 0
  have hb : 0 < 2 := by decide
  have ht (i : ℕ) (hi : i ≤ 2) : col 2 L (3/2) y i = 1 := by
    have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases he with e | e | e <;> subst i <;>
      norm_num [col,Finset.sum_range_succ,y,L,entry,fixed_loss,min_def]
  have he (i : ℕ) (hi : i ≤ 2) : y i = price 2 L (3/2) i := by
    apply fixed_unique _ hi
    intro j hj
    refine (fixed_character (channel_law _ 2) hb hj).mpr ⟨?_,(ht j hj).ge,fun _ => ht j hj⟩
    unfold y
    split
    · norm_num
    · split <;> norm_num
  have hcost : cost 2 (3/2) (price 2 L (3/2)) = cost 2 (3/2) y := by
    unfold cost
    refine sum_congr rfl fun j hj => ?_
    rw [he j (mem_days.mp hj)]
  refine ⟨⟨by norm_num,hcost.trans ?_⟩,⟨(he _ (Nat.zero_le _)).symm.trans ?_,?_⟩,?_⟩
  · norm_num [cost,rhs,sum_range_succ,y]
  · norm_num [y]
  · exact (column_congr 2 L (3/2) 0 he).symm.trans (ht 0 (Nat.zero_le _))
  · rw [← he 1 (by decide)]
    norm_num [y]

theorem half_signal_two (hc : Critical 1 (loss (lottery 1 (fun _ => 1/2)
    (by intro i; norm_num))) r) : r^2 - 7*r + 8 = 0 ∧ 1 < r ∧ r ≤ 3/2 := by
  have l := channel_law (lottery 1 (fun _ => 1/2) (by intro i; norm_num)) 1
  have hb : 0 < 1 := by decide
  have ht := geometric_root hb (q := 1/2) (by intro i; norm_num) hc
    (by norm_num [limitRatio])
  have hu := (threshold l hb hc (limit_ge _)).mp (limit_wins l)
  norm_num [sum_range_succ] at ht
  norm_num [limitRatio] at hu
  exact ⟨by linarith only [ht],critical_gt hc,by linarith only [hu]⟩

end Ski
