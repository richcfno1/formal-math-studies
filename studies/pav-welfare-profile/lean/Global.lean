import Minimal

/-! When all challengers have the same supporters, local extremality
implies simultaneous global optimality for the two objectives on the
union. For k ≥ 6 that support condition is automatic. -/

namespace Approval
open Finset
noncomputable section

variable {C V : Type} [DecidableEq C] [Fintype V]
variable {A : V → Finset C} {W U : Finset C} {i j l : C} {r d : ℕ}

def Unanimous (A : V → Finset C) (W U : Finset C) : Prop :=
  ∀ j ∈ U \ W, ∀ l ∈ U \ W, fans A j = fans A l

theorem Extremal.unanimous (e : Extremal A W U r d) (hk : cutoff r 1 < d+r) :
    Unanimous A W U := by
  have sub (i : C) (hi : i ∈ U \ W) (j : C) (hj : j ∈ U \ W) : fans A i ⊆ fans A j := by
    intro v hv
    by_contra hn
    have h := e.nonfan hj (v := v) fun h => hn (mem_fans.mpr h)
    have hx := (e.fan hi (mem_fans.mp hv)).2.2.1.2
    exact (not_lt.mpr (hx.trans ((cutoff_strict r).monotone h))) hk
  exact fun _ hi _ hj => Subset.antisymm (sub _ hi _ hj) (sub _ hj _ hi)

theorem Extremal.column_total (e : Extremal A W U r d) (hu : Unanimous A W U)
    (hj : j ∈ U \ W) (hi : i ∈ W ∪ U) : ∑ v ∈ fans A i, weight A W j v = mass A W j := by
  by_cases h : i ∈ W
  · exact e.equal_mass hj h
  rw [hu i (mem_sdiff.mpr ⟨(mem_union.mp hi).resolve_left h, h⟩) j hj]
  rfl

theorem Extremal.weighted_count (e : Extremal A W U r d) (hu : Unanimous A W U)
    (hj : j ∈ U \ W) (T : Finset C) (ht : T ⊆ W ∪ U) :
    ∑ v, weight A W j v * count T (A v) = T.card * mass A W j := by
  have h : (T.card : ℝ) * mass A W j = ∑ i ∈ T, ∑ v ∈ fans A i, weight A W j v := by
    rw [sum_congr rfl (fun _ hi => e.column_total hu hj (ht hi)), sum_const, nsmul_eq_mul]
  rw [h]
  simp only [fans, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm, count]

theorem Extremal.global_score (e : Extremal A W U r d) (hu : Unanimous A W U)
    {T : Finset C} (ht : T ⊆ W ∪ U) (hc : T.card = W.card) :
    score harm A T ≤ score harm A W := by
  obtain ⟨j,hj⟩ := card_pos.mp (e.shape.right.symm ▸ e.dist : 0 < (U \ W).card)
  have h (v : V) : points harm (count T (A v)) - weight A W j v * count T (A v) ≤
      points harm (count W (A v)) - weight A W j v * count W (A v) := by
    apply support_line harm_regular
    · unfold weight
      split
      · exact le_rfl
      exact harm_regular.le_one _
    unfold weight
    split
    · exact harm_regular.2.2 (Nat.sub_le _ _)
    next hv => simp [Nat.sub_eq_zero_of_le (e.nonfan hj hv), harm]
  have he := sum_le_sum (s := univ) (fun v _ => h v)
  rw [sum_sub_distrib,sum_sub_distrib,e.weighted_count hu hj _ ht,
    e.weighted_count hu hj W subset_union_left,hc] at he
  unfold score
  linarith only [he]

open scoped Classical in
theorem Extremal.nested (e : Extremal A W U r d) (hu : Unanimous A W U)
    (hj : j ∈ U \ W) (hi : i ∈ W \ U) (hl : l ∈ U) :
    fans A i ∩ fans A j ⊆ fans A l ∩ fans A j := by
  intro v hv
  obtain ⟨hvi,hvj⟩ := mem_inter.mp hv
  refine mem_inter.mpr ⟨?_,hvj⟩
  by_cases h : l ∈ W
  · have hy := (e.fan hj (mem_fans.mp hvj)).2.2.2
    have hs : W ∩ U ∩ A v ⊆ W ∩ A v := inter_subset_inter inter_subset_left (Subset.refl _)
    have hn : W ∩ U ∩ A v ≠ W ∩ A v := by
      intro he
      have hin : i ∈ W ∩ U ∩ A v := he.symm ▸ mem_inter.mpr ⟨(mem_sdiff.mp hi).1,mem_fans.mp hvi⟩
      exact (mem_sdiff.mp hi).2 (mem_inter.mp (mem_inter.mp hin).1).2
    have he : count (W ∩ U) (A v) = r := by
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hn⟩)
      unfold count at hy ⊢
      omega
    have ht : W ∩ U ∩ A v = W ∩ U := eq_of_subset_of_card_le inter_subset_left
      (e.shape.2.2.trans he.symm).le
    have hl' : l ∈ W ∩ U ∩ A v := ht.symm ▸ mem_inter.mpr ⟨h,hl⟩
    exact mem_fans.mpr (mem_inter.mp hl').2
  rw [hu l (mem_sdiff.mpr ⟨hl,h⟩) j hj]
  exact hvj

theorem Extremal.order_columns (e : Extremal A W U r d) (hu : Unanimous A W U)
    (hi : i ∈ W \ U) (hl : l ∈ U) :
    ((fans A i).card : ℝ) ≤ (fans A l).card := by
  classical
  obtain ⟨j,hj⟩ := card_pos.mp (e.shape.right.symm ▸ e.dist : 0 < (U \ W).card)
  have h (x : C) (hx : x ∈ W ∪ U) : ((fans A x).card : ℝ) = mass A W j +
      ∑ v ∈ fans A x ∩ fans A j, (1 - weight A W j v) := by
    have hs (v : V) : (if v ∈ fans A j then 1 - weight A W j v else 0) =
        1 - weight A W j v := by
      by_cases hv : j ∈ A v <;> simp [mem_fans, hv, weight]
    rw [← e.column_total hu hj hx, ← sum_ite_mem]
    simp_rw [hs]
    rw [sum_sub_distrib, add_sub_cancel, sum_const, nsmul_eq_mul, mul_one]
  rw [h _ (mem_union_left _ (mem_sdiff.mp hi).1), h _ (mem_union_right _ hl)]
  apply add_le_add_right
  apply sum_le_sum_of_subset_of_nonneg (e.nested hu hj hi hl)
  intro v _ _
  unfold weight
  split
  · exact sub_nonneg.mpr (harm_regular.le_one _)
  exact le_rfl.trans (sub_self (1 : ℝ)).symm.le

theorem Extremal.global_welfare (e : Extremal A W U r d) (hu : Unanimous A W U)
    {T : Finset C} (ht : T ⊆ W ∪ U) (hc : T.card = U.card) : welfare A T ≤ welfare A U := by
  let f := fun x => ((fans A x).card : ℝ)
  have hs : ∑ x ∈ T \ U, f x ≤ ∑ y ∈ U \ T, f y := by
    have he : (T \ U).card = (U \ T).card := by rw [card_sdiff,card_sdiff,inter_comm,hc]
    by_cases h : (T \ U).Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_max_image (T \ U) f h
      have hi' : i ∈ W \ U := mem_sdiff.mpr
        ⟨(mem_union.mp (ht (mem_sdiff.mp hi).1)).resolve_right (mem_sdiff.mp hi).2,
          (mem_sdiff.mp hi).2⟩
      calc
        _ ≤ ∑ _ ∈ T \ U, f i := sum_le_sum hm
        _ = ∑ _ ∈ U \ T, f i := by rw [sum_const, sum_const, he]
        _ ≤ _ := sum_le_sum fun _ hy => e.order_columns hu hi' (mem_sdiff.mp hy).1
    have h0 := not_nonempty_iff_eq_empty.mp h
    have h1 := card_eq_zero.mp (he.symm.trans (card_eq_zero.mpr h0))
    simp [h0,h1]
  rw [welfare_columns, welfare_columns, ← sdiff_union_inter T U, sum_union (disjoint_sdiff_inter T U)]
  have ha := sum_union (f := f) (disjoint_sdiff_inter U T)
  rw [sdiff_union_inter, inter_comm U T] at ha
  exact (add_le_add_left hs _).trans_eq ha.symm

theorem Extremal.global (e : Extremal A W U r d) (hk : 6 ≤ W.card)
    (hall : ∀ i, i ∈ W ∪ U) : Winner harm A W ∧ Efficient A U := by
  have h : cutoff r 1 < d+r := by
    rw [e.shape.1] at hk
    unfold cutoff
    split <;> omega
  have hu := e.unanimous h
  exact ⟨fun _ hc => e.global_score hu (fun i _ => hall i) hc,
    fun _ hc => e.global_welfare hu (fun i _ => hall i) hc⟩

end
end Approval
