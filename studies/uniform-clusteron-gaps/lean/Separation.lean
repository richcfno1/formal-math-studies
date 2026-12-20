import Uniform

open Finset
namespace Clusteron
noncomputable section

def column (n : ℕ) (c : ℕ → ℕ → ℚ) (y : ℤ) (d : ℕ) : K :=
  ∑ r ∈ Ico 1 n, scalar (c d r) * atom n (y+d) r

theorem zero_column {n d : ℕ} (hd : d ∈ Ico 1 n) (c : ℕ → ℕ → ℚ)
    (H : ∀ y : ℤ, ∑ j ∈ Ico 1 n, column n c y j = 0)
    (IH : ∀ j ∈ Ico 1 n, j < d → ∀ r ∈ Ico 1 n, c j r = 0) :
    column n c (1-d) d = 0 := by
  let y : ℤ := 1-d
  let F := column n c y
  let s := (Ico 1 n).filter (fun j => d < j)
  have he : F d + (∑ j ∈ s, F j) = 0 := by
    have h := H y
    change ∑ j ∈ Ico 1 n, F j = 0 at h
    rw [← sum_filter_add_sum_filter_not _ (fun j => d < j),add_comm] at h
    have hm : d ∈ (Ico 1 n).filter (fun j => ¬d < j) := mem_filter.mpr ⟨hd,lt_irrefl _⟩
    rw [sum_eq_single_of_mem d hm] at h
    · exact h
    intro j hj hjd
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    unfold F column
    refine sum_eq_zero fun r hr => ?_
    rw [IH j h1 (by omega) r hr,map_zero,zero_mul]
  have h0 : lin 1^(n-1) * F d = 0 := by
    apply separation (y := 1)
    · rw [eq_neg_of_add_eq_zero_left he,mul_neg,mul_sum]
      apply tiny_neg
      refine tiny_finset _ _ fun j hj => ?_
      have hjd := (mem_filter.mp hj).2
      unfold F column
      rw [mul_sum]
      refine tiny_finset _ _ fun r hr => ?_
      rw [mul_left_comm,show y+j = 1 + (-(d:ℤ)+j) by unfold y;omega]
      exact tiny_scale _ (atom_pos hr _ (by omega))
    · unfold F column
      rw [mul_sum]
      refine tiny_finset _ _ fun r hr => ?_
      rw [mul_left_comm,show y+d = 1 + (0:ℤ) by unfold y;omega]
      exact tiny_scale _ (atom_neg hr _ le_rfl)
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (lin_ne _))

theorem joint_independent {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℕ → ℚ)
    (H : ∀ y : ℤ, ∑ j ∈ Ico 1 n, column n c y j = 0) :
    ∀ d ∈ Ico 1 n, ∀ r ∈ Ico 1 n, c d r = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    have h := zero_column hd c H (fun j hj hjd => ih j hjd hj)
    unfold column at h
    rw [sub_add_cancel] at h
    exact atom_independent n hn (c d) h

end
end Clusteron
