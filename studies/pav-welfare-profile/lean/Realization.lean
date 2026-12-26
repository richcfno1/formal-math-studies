import Bloc

/-! Supporting slopes and realization by a finite unweighted election. -/

namespace Approval
open Finset
noncomputable section

variable {C : Type} [DecidableEq C] [Fintype C] {W U B : Finset C}
variable {a : ℕ → ℝ} {r d b t s : ℕ} {x : ℝ}

theorem support_line (ha : Regular a) (hlo : a s ≤ x) (hhi : x ≤ a (s - 1)) (n : ℕ) :
    points a n - x * n ≤ points a s - x * s := by
  let F := fun j : ℕ => points a j - x * j
  have step (j : ℕ) : F (j+1) = F j + (a j - x) := by
    simp only [F, points, sum_range_succ, Nat.cast_add, Nat.cast_one]
    ring
  change F n ≤ F s
  rcases le_total n s with h | h
  · suffices aux : ∀ m, n ≤ m → m ≤ s → F n ≤ F m from aux s h le_rfl
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro hjs
      rw [step]
      exact (ih (by omega)).trans (le_add_of_nonneg_right
        (sub_nonneg.mpr (hhi.trans (ha.2.2 (by omega)))))
  · induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      rw [step]
      exact (add_le_of_nonpos_right (sub_nonpos.mpr ((ha.2.2 hj).trans hlo))).trans ih

theorem bloc_wins (ha : Regular a) (hW : count W B = s) (hm : (t : ℝ) = b * x)
    (hlo : a s ≤ x) (hhi : x ≤ a (s - 1)) : Winner a (bloc B b t) W := by
  intro T ht
  rw [bloc_score ha, bloc_score ha, ht, hW, hm]
  linarith only [mul_le_mul_of_nonneg_left (support_line ha hlo hhi (count T B))
    (Nat.cast_nonneg (α := ℝ) b)]

theorem bloc_efficient (hu : count U B = min U.card B.card) (ht : t ≤ b) :
    Efficient (bloc B b t) U := by
  intro T he
  have h : count T B ≤ count U B := by
    rw [hu, ← he]
    exact le_min (count_le _ _) (card_le_card inter_subset_right)
  rw [bloc_welfare, bloc_welfare, he]
  linarith only [mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ht : (t : ℝ) ≤ b))
    (sub_nonneg.mpr (Nat.cast_le.mpr h : (count T B : ℝ) ≤ count U B))]

/-- All ratios realized by actual elections with the given overlap and a
global winner. The denominator must be positive. -/
def ratios (a : ℕ → ℝ) (r d : ℕ) : Set ℝ :=
  {q | ∃ (C V : Type) (_ : Fintype C) (_ : DecidableEq C) (_ : Fintype V)
    (A : V → Finset C) (W U : Finset C), Shape W U r d ∧
      Winner a A W ∧ Efficient A U ∧ 0 < welfare A U ∧ welfare A W / welfare A U = q}

theorem realize (ha : Regular a) (hd : 0 < d) (hs : s ≤ d+r)
    (hb : 0 < b) (hm : (t : ℝ) = b * x)
    (hlo : a s ≤ x) (hhi : x ≤ a (s - 1)) :
    num r d s x / den r d s x ∈ ratios a r d := by
  obtain ⟨W,U,B,h,hW,hU,hB⟩ := committees r d s hs
  have hmin : count U B = min U.card B.card := by
    rw [hU,h.2.1,hB]; omega
  have hx : 0 ≤ x := (ha.2.1 s).trans hlo
  have ht : t ≤ b := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [hm]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hhi.trans (ha.le_one _))
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hnum : welfare (bloc B b t) W = b * num r d s x := by
    rw [bloc_welfare, hW, h.1, Nat.cast_add, hm, num]
    ring
  have hden : welfare (bloc B b t) U = b * den r d s x := by
    rw [bloc_welfare, hU, h.2.1, Nat.cast_add, Nat.cast_add, hm, den]
    ring
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, bloc B b t, W, U, h,
    bloc_wins ha hW hm hlo hhi, bloc_efficient hmin ht, ?_, ?_⟩
  · rw [hden]; exact mul_pos hb' (den_pos hd _ _ hx)
  rw [hnum,hden,mul_div_mul_left _ _ hb'.ne']

theorem piece_attained (ha : Regular a) (hd : 0 < d) (hs : s ≤ d+r)
    (hb : 0 < b) (hm : (t : ℝ) = b * a s) :
    piece a r d s ∈ ratios a r d := by
  exact realize ha hd hs hb hm le_rfl (ha.2.2 (Nat.sub_le _ _))

theorem ratios_bound (ha : Regular a) (hd : 0 < d) {q : ℝ} (h : q ∈ ratios a r d) :
    profile a r d ≤ q := by
  obtain ⟨C,V,_,_,_,A,W,U,hshape,hw,_,hu,rfl⟩ := h
  exact (le_div_iff₀ hu).mpr (stable_bound hshape ha hd hw.stable)

end
end Approval
