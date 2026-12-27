import Population

/-! At the smallest electorate every incumbent's supporters are either
exactly the challenger's supporters or one voter outside that group. -/

namespace Approval
open Finset
noncomputable section
variable {C V : Type} [DecidableEq C] [Fintype V]
variable {A : V → Finset C} {W U : Finset C} {i j : C} {r d : ℕ}

theorem Extremal.mass_one (e : Extremal A W U r d) (hn : Fintype.card V = W.card+1)
    (hj : j ∈ U \ W) : mass A W j = 1 := by
  refine le_antisymm ?_ (e.mass_lower hj)
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < W.card+1)
  rw [mul_one]
  simpa [hn] using e.mass_upper hj

theorem Extremal.private_count (e : Extremal A W U r d) (hn : Fintype.card V = W.card+1)
    (hj : j ∈ U \ W) {v : V} (hv : j ∉ A v) : count W (A v) = 1 := by
  have hx := e.mass_identity hj
  rw [e.mass_one hn hj, mul_one] at hx
  have he : ∑ u, ((count W (A u) : ℝ) * weight A W j u +
      if j ∈ A u then weight A W j u else 0) = ∑ _ : V, (1 : ℝ) :=
    hx.symm.trans (by simp [hn])
  have h := (sum_eq_sum_iff_of_le (fun u _ => e.voter_cap hj u)).mp he v (mem_univ _)
  simpa [weight,hv] using h

theorem Extremal.column (e : Extremal A W U r d) (hn : Fintype.card V = W.card+1)
    (hj : j ∈ U \ W) (hi : i ∈ W) :
    fans A i = fans A j ∨ ((fans A i).card = 1 ∧ Disjoint (fans A i) (fans A j)) := by
  classical
  by_cases hs : fans A i ⊆ fans A j
  · exact Or.inl (equal_set (weight_pos A W j) hs (e.equal_mass hj hi))
  rw [Finset.not_subset] at hs
  obtain ⟨v,hv,hv'⟩ := hs
  have he : ({v} : Finset V) = fans A i := by
    apply equal_set (weight_pos A W j) (singleton_subset_iff.mpr hv)
    rw [sum_singleton, e.equal_mass hj hi, e.mass_one hn hj]
    exact ite_eq_right (show j ∉ A v from fun h => hv' (mem_fans.mpr h))
  right
  rw [← he]
  exact ⟨card_singleton _, disjoint_singleton_left.mpr hv'⟩

theorem Extremal.same_choices (e : Extremal A W U r d) (hn : Fintype.card V = W.card+1)
    (hj : j ∈ U \ W) {v u : V} (hv : v ∈ fans A j) (hu : u ∈ fans A j) :
    W ∩ A v = W ∩ A u := by
  ext i
  by_cases hi : i ∈ W
  · rcases e.column hn hj hi with he | he
    · simp only [mem_inter, hi, true_and, ← mem_fans, he, hv, hu]
    · have hv' : i ∉ A v := fun h => disjoint_left.mp he.2 (mem_fans.mpr h) hv
      have hu' : i ∉ A u := fun h => disjoint_left.mp he.2 (mem_fans.mpr h) hu
      simp [hv', hu']
  simp [hi]

theorem Extremal.bloc_card (e : Extremal A W U r d) (hn : Fintype.card V = W.card+1)
    (hj : j ∈ U \ W) {v : V} (hv : v ∈ fans A j) :
    (fans A j).card = count W (A v) + 1 := by
  have h (u : V) (hu : u ∈ fans A j) : weight A W j u = harm (count W (A v)) := by
    rw [weight, ite_eq_left (mem_fans.mp hu), count, e.same_choices hn hj hu hv]
    rfl
  have he := e.mass_one hn hj
  rw [mass, sum_eq_card_nsmul h, nsmul_eq_mul, harm, ← mul_div_assoc, mul_one,
    div_eq_iff (by positivity : (count W (A v) : ℝ) + 1 ≠ 0), one_mul] at he
  exact_mod_cast he

theorem Extremal.common_fans (e : Extremal A W U r d) (hn : Fintype.card V = W.card+1)
    (hj : j ∈ U \ W) {l : C} (hl : l ∈ U \ W) : fans A j = fans A l := by
  obtain ⟨v,hv⟩ := e.fans_nonempty hj
  have hp := (e.fan hj (mem_fans.mp hv)).1
  obtain ⟨i,hi⟩ := card_pos.mp hp
  obtain ⟨hi,hvi⟩ := mem_inter.mp hi
  have he : fans A i = fans A j := (e.column hn hj hi).resolve_right fun h =>
    disjoint_left.mp h.2 (mem_fans.mpr hvi) hv
  have hc : 1 < (fans A i).card := by rw [he, e.bloc_card hn hj hv]; omega
  exact he.symm.trans ((e.column hn hl hi).resolve_right fun h => hc.ne' h.1)

end
end Approval
