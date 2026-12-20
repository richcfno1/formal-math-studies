import Independent

open Finset
namespace Clusteron
noncomputable section

theorem collapsed {n : ℕ} (hn : 2 ≤ n) :
    ((n-1:ℕ):K) * (∑ r ∈ Ico 1 n, scalar (chance n flat r) * atom n 1 r) =
      ∑ r ∈ Ico 1 n, atom n 1 r := by
  have H := V_diff hn 0
  rw [V_closed hn,V_closed hn,zero_add] at H
  exact H.symm.trans (simple_sum hn).symm

/-- Khovanova and Wang, ECA 4:3 (2024), Conjecture 7.1. -/
theorem conjecture_7_1 {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n-1) :
    chance n flat r = 1 / ((n-1:ℕ):ℚ) := by
  let c (j : ℕ) := ((n-1:ℕ):ℚ)*chance n flat j - 1
  have H : (∑ j ∈ Ico 1 n, scalar (c j) * atom n 1 j) = 0 := by
    have h := sub_eq_zero.mpr (collapsed hn)
    rw [mul_sum,← sum_sub_distrib] at h
    rw [← h]
    refine sum_congr rfl fun j _ => ?_
    rw [show c j = ((n-1:ℕ):ℚ)*chance n flat j - 1 from rfl,map_sub,map_mul,map_natCast,map_one]
    ring
  have h := atom_independent n hn c H r (mem_Ico.mpr ⟨hr,by omega⟩)
  unfold c at h
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (show n-1 ≠ 0 by omega)),mul_comm]
  exact sub_eq_zero.mp h

end
end Clusteron
