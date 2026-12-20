import Tails

open Finset
namespace Clusteron
noncomputable section

/-- A finite antidifference after translating all terminal kernels to a
common consecutive pair of poles. -/
def V (n : ℕ) (y : ℤ) :=
  A n y + ((n-1:ℕ):K) * mix scalar n flat (posTail n y)

theorem bridge_sum {n : ℕ} (hn : 2 ≤ n) (y : ℤ) :
    A n (y-n) - A n y = ((n-1:ℕ):K) * (mix scalar n flat (negTail n y) +
      mix scalar n flat (posTail n y)) := by
  calc
    _ = ∑ j ∈ range n, (-A n (y-n+↑(j+1)) - -A n (y-n+j)) := by
      rw [sum_range_sub (fun j : ℕ => -A n (y-n+j))]
      simp only [Nat.cast_zero,add_zero,sub_add_cancel]
      ring
    _ = ∑ j ∈ range n, ((n-1:ℕ):K) *
        mix scalar n flat (fun d r => atom n (y-n+j+d) r) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← flat_resolution hn,← A_diff hn,
        show y-n+↑(i+1) = y-n+i+1 by omega]
      ring
    _ = _ := by
      rw [← mul_sum,mix_sum,← mix_add]
      congr 1
      exact mix_congr _ _ _ (fun d hd r _ => join_tails n y hd r)

theorem V_neg {n : ℕ} (hn : 2 ≤ n) (y : ℤ) :
    V n y = A n (y-n) - ((n-1:ℕ):K) * mix scalar n flat (negTail n y) := by
  have H := sub_eq_iff_eq_add.mp (bridge_sum hn y)
  rw [V,H]
  ring

theorem V_diff {n : ℕ} (hn : 2 ≤ n) (y : ℤ) :
    V n y - V n (y+1) =
      ((n-1:ℕ):K) * ∑ r ∈ Ico 1 n, scalar (chance n flat r) * atom n (y+1) r := by
  let P := posTail n y
  let Q := posTail n (y+1)
  let F := fun d r : ℕ => atom n (y+d) r
  let G := fun _ r : ℕ => atom n (y+1) r
  have H : mix scalar n flat F + mix scalar n flat P =
      mix scalar n flat G + mix scalar n flat Q := by
    rw [← mix_add,← mix_add]
    refine mix_congr _ _ _ (fun d hd r _ => ?_)
    have hh := tail_diff n y hd r
    unfold F G P Q
    rw [sub_eq_iff_eq_add.mp hh]
    ring
  have H1 : A n y - A n (y+1) = ((n-1:ℕ):K) * mix scalar n flat F := by
    rw [A_diff hn,flat_resolution hn]
  have H2 := sub_eq_iff_eq_add.mp H1
  rw [← mix_marginal]
  change A n y + _ * mix scalar n flat P - (A n (y+1) + _ * mix scalar n flat Q) =
    _ * mix scalar n flat G
  rw [H2,show mix scalar n flat F =
      mix scalar n flat G + mix scalar n flat Q - mix scalar n flat P
      from eq_sub_of_add_eq H]
  ring

end
end Clusteron
