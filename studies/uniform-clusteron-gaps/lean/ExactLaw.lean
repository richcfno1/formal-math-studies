import Coefficients

open Finset
namespace Clusteron
noncomputable section

theorem cumulative {n : ℕ} (hn : 2 ≤ n) (y : ℤ) (m : ℕ) :
    (∑ d ∈ Ico 1 (m+1), column n (jointFormula n) y d) =
      ∑ j ∈ range (m+1), scalar (weight n j) * piece n y j m := by
  induction m with
  | zero => simp [piece_self hn]
  | succ m ih =>
    rw [sum_Ico_succ_top (by omega),ih,formula_column hn,sum_range_succ _ (m+1)]
    rw [piece_self hn,mul_zero,add_zero,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring

theorem formula_resolution {n : ℕ} (hn : 2 ≤ n) (y : ℤ) :
    (∑ d ∈ Ico 1 n, column n (jointFormula n) y d) = potential (w y) n flat := by
  have h := cumulative hn y (n-1)
  rw [Nat.sub_add_cancel (by omega)] at h
  exact h.trans (partial_fractions hn y).symm

theorem terminal_resolution {n : ℕ} (hn : 2 ≤ n) (y : ℤ) :
    (∑ d ∈ Ico 1 n, column n (law n flat) y d) = potential (w y) n flat := by
  rw [flat_resolution hn,mix,sum_comm]
  rfl

/-- Full joint distribution of the leftmost room and double-gap location. -/
theorem exact_law {n d r : ℕ} (hn : 2 ≤ n) (hd : d ∈ Ico 1 n) (hr : r ∈ Ico 1 n) :
    law n flat d r = jointFormula n d r := by
  let c (d r : ℕ) := law n flat d r - jointFormula n d r
  have H (y : ℤ) : (∑ d ∈ Ico 1 n, column n c y d) = 0 := by
    have h := sub_eq_zero.mpr ((terminal_resolution hn y).trans
      (formula_resolution hn y).symm)
    simp only [column,c,map_sub,sub_mul,sum_sub_distrib]
    exact h
  exact sub_eq_zero.mp (joint_independent hn c H d hd r hr)

end
end Clusteron
