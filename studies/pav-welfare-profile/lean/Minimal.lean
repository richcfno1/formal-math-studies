import Columns

/-! Exact incidence structure of the smallest tight elections. -/

namespace Approval
open Finset
noncomputable section

variable {C V : Type} [DecidableEq C] [Fintype V]
variable {A : V → Finset C} {W U : Finset C} {r d : ℕ}

/-- Only incidences on the union of the two committees are specified.
The bloc F votes for S and all newcomers. The other voters are in
bijection with the remaining incumbents, one private supporter each. -/
def Canonical (A : V → Finset C) (W U : Finset C) (r d : ℕ) : Prop :=
  ∃ S ⊆ W, ∃ F : Finset V,
    Crossing r d S.card ∧ (U ∩ S).card = min r S.card ∧ F.card = S.card+1 ∧
    (∀ j ∈ U \ W, fans A j = F) ∧
    (∀ i ∈ S, fans A i = F) ∧
    (∀ i ∈ W \ S, (fans A i).card = 1 ∧ Disjoint (fans A i) F) ∧
    (∀ v ∉ F, count W (A v) = 1)

theorem Extremal.canonical (e : Extremal A W U r d) (hn : Fintype.card V = W.card+1) :
    Canonical A W U r d := by
  obtain ⟨j,hj⟩ := card_pos.mp (e.shape.right.symm ▸ e.dist : 0 < (U \ W).card)
  obtain ⟨v,hv⟩ := e.fans_nonempty hj
  obtain ⟨_,_,hc,hy⟩ := e.fan hj (mem_fans.mp hv)
  refine ⟨W ∩ A v, inter_subset_left, fans A j, hc, ?_, e.bloc_card hn hj hv,
    fun _ hl => e.common_fans hn hl hj, ?_, ?_, ?_⟩
  · rw [← inter_assoc, inter_comm U W]
    exact hy
  · intro i hi
    obtain ⟨hi,hvi⟩ := mem_inter.mp hi
    exact (e.column hn hj hi).resolve_right fun h =>
      disjoint_left.mp h.2 (mem_fans.mpr hvi) hv
  · intro i hi
    obtain ⟨hi,hnv⟩ := mem_sdiff.mp hi
    exact (e.column hn hj hi).resolve_left fun h =>
      hnv (mem_inter.mpr ⟨hi, mem_fans.mp (h.symm ▸ hv)⟩)
  · intro u hu
    exact e.private_count hn hj fun h => hu (mem_fans.mpr h)

theorem welfare_columns (A : V → Finset C) (T : Finset C) :
    welfare A T = ∑ i ∈ T, ((fans A i).card : ℝ) := by
  simp only [fans, ← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
  rfl

theorem canonical_tight (h : Shape W U r d) (hd : 0 < d) (hc : Canonical A W U r d) :
    welfare A W = profile harm r d * welfare A U := by
  obtain ⟨S,hS,F,hx,hu,hF,hJ,hI,hP,_⟩ := hc
  have formula (T : Finset C) (hT : T ⊆ W) :
      ∑ i ∈ T, ((fans A i).card : ℝ) = T.card + (T ∩ S).card * (S.card : ℝ) := by
    have he (i : C) (hi : i ∈ T) :
        ((fans A i).card : ℝ) = 1 + if i ∈ S then (S.card : ℝ) else 0 := by
      by_cases hi' : i ∈ S
      · rw [hI i hi', hF, ite_eq_left hi', Nat.cast_add_one, add_comm]
      rw [(hP i (mem_sdiff.mpr ⟨hT hi, hi'⟩)).1, ite_eq_right hi']
      simp
    rw [sum_congr rfl he, sum_add_distrib, sum_ite_mem, sum_const, sum_const]
    simp
  have hw : welfare A W = top (d+r) S.card := by
    rw [welfare_columns, formula W (Subset.refl _), inter_eq_right.mpr hS, h.1, top]
    simp
  have he : welfare A U = base r d S.card := by
    have hsplit := sum_union (f := fun i => ((fans A i).card : ℝ)) (disjoint_sdiff_inter U W)
    rw [sdiff_union_inter] at hsplit
    rw [welfare_columns, hsplit, formula (U ∩ W) inter_subset_right,
      inter_assoc, inter_eq_right.mpr hS, hu, inter_comm U W, h.2.2,
      sum_congr rfl (fun i hi => congrArg (fun T : Finset V => (T.card : ℝ)) (hJ i hi)),
      sum_const, nsmul_eq_mul, h.right, hF, base]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    ring
  have hs := (card_le_card hS).trans_eq h.1
  rw [hw, he, ← (minimizer_iff hd hs).mpr hx, harmonic_piece hd,
    div_mul_cancel₀ _ (Nat.cast_pos.mpr (base_pos hd _ _)).ne']

theorem minimal_iff (h : Shape W U r d) (hd : 0 < d) (hk : 2 ≤ d+r)
    (hw : Stable harm A W) (hu : 0 < welfare A U) (hn : Fintype.card V = W.card+1) :
    welfare A W = profile harm r d * welfare A U ↔ Canonical A W U r d :=
  ⟨fun he => Extremal.canonical ⟨h,hd,hk,hw,hu,he⟩ hn, canonical_tight h hd⟩

end
end Approval
