import RHPlacements

/-! # Strict comparisons at all nontrivial rook degrees -/

namespace Rook
open Finset
noncomputable section
variable {n k : ℕ} {b c : Board n}

def chooseCost (k i : ℕ) : ℝ := i.choose k

theorem choose_second (k j : ℕ) : second (chooseCost (k+2)) j = chooseCost k j :=
  congrFun (test_second k 0) j |> fun h => by simpa [test,second,chooseCost] using h

theorem choose_convex (k : ℕ) : ConvexCost (chooseCost k) := by
  intro j
  match k with
  | 0 => simp [second,chooseCost]; norm_num
  | 1 => simp [second,chooseCost]; ring_nf; exact le_rfl
  | k+2 => rw [choose_second,chooseCost]; exact Nat.cast_nonneg _

theorem score_iff :
    score b (chooseCost k) ≤ score c (chooseCost k) ↔ rook b k ≤ rook c k := by
  have hpos : 0 < ((n-k).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold chooseCost
  rw [moment_real, moment_real, mul_le_mul_iff_right₀ hpos]
  exact Nat.cast_le

theorem rook_order (hb : Ferrers b) (hc : Ferrers c)
    (ho : Wider (roots b) (roots c)) (k : ℕ) : rook b k ≤ rook c k :=
  score_iff.mp (convex_order hb hc ho (choose_convex k)).1

theorem rook_witness (h : 0 < rook c k) : ∃ j, Reach c j ∧ k ≤ j := by
  by_contra! hn
  have he : (∑ σ : Assignment n, (hits c σ).choose k) = 0 :=
    sum_eq_zero fun σ _ => Nat.choose_eq_zero_of_lt (hn _ ⟨σ,rfl⟩)
  rw [moment] at he
  exact (Nat.mul_pos (Nat.factorial_pos _) h).ne' he

theorem reach_between (hc : Ferrers c) {a d j : ℕ} (ha : Reach c a) (hd : Reach c d)
    (hl : a ≤ j) (hu : j ≤ d) : Reach c j := by
  rw [support hc] at ha hd ⊢
  exact ⟨hu.trans hd.1,fun x hx => by have := ha.2 x hx; have := hd.2 x hx; omega⟩

theorem rook_strict (hb : Ferrers b) (hc : Ferrers c)
    (ho : Wider (roots b) (roots c)) (hne : roots b ≠ roots c) (hk : 2 ≤ k)
    (hpos : 0 < rook c k) : rook b k < rook c k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 2 m] at hpos ⊢
  have hh := convex_order hb hc ho (choose_convex (m+2))
  apply lt_of_le_of_ne (rook_order hb hc ho _)
  intro heq
  have hf := (hh.2.1.mp (le_antisymm hh.1 (score_iff.mpr heq.ge))).resolve_left hne
  obtain ⟨j,hj,hj'⟩ := interior hb hc ho hne
  have hu : ∃ r, Reach c r ∧ Reach c (r+2) ∧ m ≤ r := by
    by_cases hm : m ≤ j
    · exact ⟨j,hj,hj',hm⟩
    obtain ⟨a,ha,ha'⟩ := rook_witness hpos
    exact ⟨m, reach_between hc hj ha (by omega) (by omega),
      reach_between hc hj ha (by omega) ha',le_rfl⟩
  obtain ⟨r,hr,hr',hm⟩ := hu
  have hz := hf r hr hr'
  rw [choose_second,chooseCost,Nat.cast_eq_zero] at hz
  exact (Nat.choose_pos hm).ne' hz

end
end Rook
