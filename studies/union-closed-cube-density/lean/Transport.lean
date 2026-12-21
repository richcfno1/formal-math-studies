import Cells

/-! # Transporting weighted sums through the closure map -/

namespace Trigger
open Finset
variable {α : Type} [LinearOrder α] [Fintype α] {C : Finset α → Finset α}

/-- The density divides a closed row's mass equally among its generators. -/
theorem density_sum (h : ClosedMap C) (a f : Finset α → ℝ) :
    (∑ s : Finset α, density C a s * f (C s)) = ∑ x ∈ rows C, a x * f x := by
  have hm : ∀ s ∈ (univ : Finset (Finset α)), C s ∈ rows C :=
    fun s _ => mem_filter.mpr ⟨mem_univ _,h.2.2 s⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun x hx => ?_
  have hp := cell_pos C x
  rw [(mem_filter.mp hx).2] at hp
  change (∑ s ∈ cell C x, density C a s * f (C s)) = _
  calc
    _ = ∑ _s ∈ cell C x, a x / (cell C x).card * f x := by
      refine sum_congr rfl fun s hs => ?_
      rw [density,(cell_mem _ _ _).mp hs]
    _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem density_filter (h : ClosedMap C) (a : Finset α → ℝ) (p : Finset α → Prop)
    [DecidablePred p] :
    (∑ s : Finset α with p (C s), density C a s) = ∑ x ∈ rows C with p x, a x := by
  simpa only [sum_filter,mul_ite,mul_one,mul_zero] using
    density_sum h a (fun x => if p x then 1 else 0)

/-- If deleting i from the closure gives a closed row, each generator
of that closure must contain i whenever the closure contains i. -/
theorem reserve_upper (h : ClosedMap C) (a : Finset α → ℝ) (i : α) :
    (∑ s ∈ (univ.erase i).powerset,
      if C ((C (insert i s)).erase i) = (C (insert i s)).erase i
      then density C a (insert i s) else 0) =
    ∑ x ∈ rows C with i ∈ x ∧ C (x.erase i) = x.erase i, a x := by
  rw [← density_filter h a (fun x => i ∈ x ∧ C (x.erase i) = x.erase i),← sum_filter]
  have must (t : Finset α) (hi : i ∈ C t) (hc : C ((C t).erase i) = (C t).erase i) :
      i ∈ t := by
    by_contra no
    have hj := h.2.1 _ _ (subset_erase.mpr ⟨h.1 t,no⟩) hi
    rw [hc] at hj
    exact notMem_erase _ _ hj
  refine sum_bij' (fun s _ => insert i s) (fun t _ => t.erase i) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _, h.1 _ (mem_insert_self _ _), (mem_filter.mp hs).2⟩
  · intro t ht
    obtain ⟨_,hi,hc⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_erase.mpr
      ⟨subset_univ _,notMem_erase _ _⟩),by rwa [insert_erase (must t hi hc)]⟩
  · intro s hs
    exact erase_insert (subset_erase.mp (mem_powerset.mp (mem_filter.mp hs).1)).2
  · intro t ht
    obtain ⟨_,hi,hc⟩ := mem_filter.mp ht
    exact insert_erase (must t hi hc)

theorem reserve_lower (h : ClosedMap C) (a : Finset α → ℝ) (i : α) :
    (∑ s ∈ (univ.erase i).powerset,
      if i ∉ C s ∧ C (insert i (C s)) = insert i (C s) then density C a s else 0) =
    ∑ x ∈ rows C with i ∉ x ∧ C (insert i x) = insert i x, a x := by
  rw [← density_filter h a (fun x => i ∉ x ∧ C (insert i x) = insert i x),← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext s
  rw [mem_filter,mem_filter]
  exact ⟨fun e => ⟨mem_univ _,e.2⟩,fun e =>
    ⟨mem_powerset.mpr (subset_erase.mpr ⟨subset_univ _,notMem_mono (h.1 _) e.2.1⟩),e.2⟩⟩

/-- The upper and lower reserves correspond to adjacent pairs of closed
rows. A decreasing weight can only increase when the upper row loses i. -/
theorem reserve_le {a : Finset α → ℝ} (h : ClosedMap C) (ha : Decr a) (i : α) :
    (∑ s ∈ (univ.erase i).powerset,
      if C ((C (insert i s)).erase i) = (C (insert i s)).erase i
      then density C a (insert i s) else 0) ≤
    ∑ s ∈ (univ.erase i).powerset,
      if i ∉ C s ∧ C (insert i (C s)) = insert i (C s) then density C a s else 0 := by
  rw [reserve_upper h, reserve_lower h]
  calc
    _ ≤ ∑ x ∈ rows C with i ∈ x ∧ C (x.erase i) = x.erase i, a (x.erase i) :=
      sum_le_sum fun x _ => ha.2 _ _ (erase_subset i x)
    _ = _ := by
      refine sum_bij' (fun x _ => x.erase i) (fun y _ => insert i y) ?_ ?_ ?_ ?_
        (fun _ _ => rfl)
      · intro x hx
        obtain ⟨hm,hi,hc⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,notMem_erase _ _,
          by rw [insert_erase hi]; exact (mem_filter.mp hm).2⟩
      · intro y hy
        obtain ⟨hm,hi,hc⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,mem_insert_self _ _,
          by rw [erase_insert hi]; exact (mem_filter.mp hm).2⟩
      · exact fun _ hx => insert_erase (mem_filter.mp hx).2.1
      · exact fun _ hy => erase_insert (mem_filter.mp hy).2.1

end Trigger
