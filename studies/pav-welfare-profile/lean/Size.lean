import Minimal

/-! Simultaneous sharpness for the number of voters and candidates. -/

namespace Approval
open Finset
noncomputable section

variable {r d s : ℕ}

theorem minimal_witness (hd : 0 < d) (hk : 2 ≤ d+r) (hs : s ≤ d+r)
    (hc : Crossing r d s) :
    ∃ (V : Type) (_ : Fintype V) (A : V → Finset (Fin (d+r+d))) (W U : Finset (Fin (d+r+d))),
      Fintype.card V = d+r+1 ∧ Winner harm A W ∧ Efficient A U ∧
      Extremal A W U r d ∧ Canonical A W U r d ∧
      welfare A W = top (d+r) s ∧ welfare A U = base r d s := by
  obtain ⟨W,U,B,h,hW,hU,hB⟩ := committees r d s hs
  let A := bloc B (s+1) 1
  have hn : Fintype.card (Fin (s+1) ⊕ (Fin 1 × ↥(Bᶜ : Finset _))) = d+r+1 := by
    simp [hB]
    omega
  have hmin : count U B = min U.card B.card := by rw [hU,h.2.1,hB]; omega
  have hm : ((1 : ℕ) : ℝ) = ((s+1 : ℕ) : ℝ) * harm s := by
    rw [harm, Nat.cast_one, Nat.cast_add_one]
    field_simp
  have hw : Winner harm A W :=
    bloc_wins harm_regular hW hm le_rfl (harm_regular.2.2 (Nat.sub_le _ _))
  have hu : Efficient A U := bloc_efficient hmin (Nat.succ_pos _)
  have hnum : welfare A W = top (d+r) s := by
    rw [bloc_welfare, hW, h.1, top]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    ring
  have hden : welfare A U = base r d s := by
    rw [bloc_welfare, hU, h.2.1, base]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    ring
  have hp : 0 < (base r d s : ℝ) := Nat.cast_pos.mpr (base_pos hd _ _)
  have he : Extremal A W U r d := by
    refine ⟨h,hd,hk,hw.stable,hden.symm ▸ hp,?_⟩
    rw [hnum, hden, ← (minimizer_iff hd hs).mpr hc, harmonic_piece hd, div_mul_cancel₀ _ hp.ne']
  exact ⟨_, _, A, W, U, hn, hw, hu, he, he.canonical (by rw [hn,h.1]), hnum, hden⟩

theorem sharp_size (r : ℕ) (hd : 0 < d) (hk : 2 ≤ d+r) :
    ∃ (V : Type) (_ : Fintype V) (A : V → Finset (Fin (d+r+d))) (W U : Finset (Fin (d+r+d))),
      Fintype.card V = d+r+1 ∧ Winner harm A W ∧ Efficient A U ∧ Extremal A W U r d := by
  obtain ⟨s, hs, he⟩ := profile_attained harm r d
  obtain ⟨V,hV,A,W,U,hn,hw,hu,ht,_⟩ := minimal_witness hd hk hs ((minimizer_iff hd hs).mp he)
  exact ⟨V,hV,A,W,U,hn,hw,hu,ht⟩

end
end Approval
