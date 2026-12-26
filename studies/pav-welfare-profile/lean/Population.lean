import Electorate

/-! A sharp lower bound on the number of voters at equality. -/

namespace Approval
open Finset
noncomputable section

variable {C V : Type} [DecidableEq C] [Fintype V]
variable {A : V → Finset C} {W U : Finset C} {i j : C} {r d : ℕ}

omit [Fintype V] in
theorem equal_set {S T : Finset V} {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (hs : S ⊆ T) (he : ∑ v ∈ S, w v = ∑ v ∈ T, w v) : S = T := by
  classical
  apply Subset.antisymm hs
  intro v hv
  by_contra hn
  have h := sum_le_sum_of_subset_of_nonneg (f := w) (insert_subset hv hs)
    (fun x _ _ => (hw x).le)
  rw [sum_insert hn, he] at h
  exact (not_lt.mpr h) (lt_add_of_pos_left _ (hw v))

theorem Extremal.fans_nonempty (e : Extremal A W U r d) (hj : j ∈ U \ W) :
    (fans A j).Nonempty := by
  by_contra! h
  have hm : mass A W j = 0 := by simp [mass, h]
  have hz (v : V) : count W (A v) = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,hv⟩ := mem_inter.mp hi
    have he := (e.equal_mass hj hi).trans hm
    exact (weight_pos A W j v).ne' ((sum_eq_zero_iff_of_nonneg
      (fun x _ => (weight_pos A W j x).le)).mp he v (mem_fans.mpr hv))
  have hp : 0 < welfare A W := e.tight.symm ▸ (mul_pos (profile_pos harm_regular e.dist r) e.positive)
  simp [welfare, hz] at hp

theorem Extremal.private_exists (e : Extremal A W U r d) (hj : j ∈ U \ W) :
    ∃ i ∈ W, ∃ u ∈ fans A i, u ∉ fans A j := by
  obtain ⟨v,hv⟩ := e.fans_nonempty hj
  have hl := (e.fan hj (mem_fans.mp hv)).2.1
  have hex : ∃ i ∈ W, i ∉ A v := by
    by_contra! hs
    rw [count, inter_eq_left.mpr hs] at hl
    exact (lt_irrefl _) hl
  obtain ⟨i,hi,hn⟩ := hex
  have h : ¬ fans A i ⊆ fans A j := by
    intro hs
    have he := equal_set (weight_pos A W j) hs (e.equal_mass hj hi)
    exact hn (mem_fans.mp (he.symm ▸ hv))
  rw [Finset.not_subset] at h
  obtain ⟨u,hu,hu'⟩ := h
  exact ⟨i,hi,u,hu,hu'⟩

theorem Extremal.mass_lower (e : Extremal A W U r d) (hj : j ∈ U \ W) :
    1 ≤ mass A W j := by
  obtain ⟨i,hi,u,hu,hu'⟩ := e.private_exists hj
  rw [← e.equal_mass hj hi]
  have hw := single_le_sum (f := weight A W j) (fun x _ => (weight_pos A W j x).le) hu
  simpa [weight, show j ∉ A u from fun h => hu' (mem_fans.mpr h)] using hw

theorem Extremal.mass_identity (e : Extremal A W U r d) (hj : j ∈ U \ W) :
    (W.card + 1 : ℝ) * mass A W j =
      ∑ v, ((count W (A v) : ℝ) * weight A W j v +
        if j ∈ A v then weight A W j v else 0) := by
  have h : (W.card : ℝ) * mass A W j = ∑ i ∈ W, ∑ v ∈ fans A i, weight A W j v := by
    rw [sum_congr rfl (fun i hi => e.equal_mass hj hi), sum_const, nsmul_eq_mul]
  rw [add_mul, one_mul, h, sum_add_distrib]
  congr 1
  · simp only [fans, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, count]
  · rw [mass, fans, sum_filter]

theorem Extremal.voter_cap (e : Extremal A W U r d) (hj : j ∈ U \ W) (v : V) :
    (count W (A v) : ℝ) * weight A W j v +
        (if j ∈ A v then weight A W j v else 0) ≤ 1 := by
  by_cases hv : j ∈ A v
  · simp only [weight, hv, ite_true, harm]
    apply le_of_eq
    field_simp
  simpa [weight,hv] using (show (count W (A v) : ℝ) ≤ 1 by exact_mod_cast e.nonfan hj hv)

theorem Extremal.mass_upper (e : Extremal A W U r d) (hj : j ∈ U \ W) :
    (W.card + 1 : ℝ) * mass A W j ≤ Fintype.card V := by
  rw [e.mass_identity hj]
  exact (sum_le_sum (s := univ) (fun v _ => e.voter_cap hj v)).trans_eq (by simp)

theorem Extremal.population (e : Extremal A W U r d) : W.card + 1 ≤ Fintype.card V := by
  obtain ⟨j,hj⟩ := card_pos.mp (e.shape.right.symm ▸ e.dist : 0 < (U \ W).card)
  have h := (le_mul_of_one_le_right (by positivity : 0 ≤ (W.card + 1 : ℝ))
    (e.mass_lower hj)).trans (e.mass_upper hj)
  exact_mod_cast h

end
end Approval
