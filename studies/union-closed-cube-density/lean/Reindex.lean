import Cells

/-! # Counting the same weighted Boolean edges from either endpoint -/

namespace Trigger
open Finset
variable {α : Type} [LinearOrder α] [Fintype α] {C : Finset α → Finset α}

/-- Pair each subset missing i with the set obtained by adding i. -/
theorem cube_sides (i : α) (g : Finset α → ℝ) :
    (∑ s : Finset α, g s) = ∑ s ∈ (univ.erase i).powerset, (g s + g (insert i s)) := by
  let V := univ.erase i
  have hi : i ∉ V := notMem_erase _ _
  have hd : Disjoint V.powerset (V.powerset.image (insert i)) := by
    refine disjoint_left.mpr ?_
    intro s hs h
    obtain ⟨u, _, rfl⟩ := mem_image.mp h
    exact hi (mem_powerset.mp hs (mem_insert_self i u))
  have hinj : Set.InjOn (fun u : Finset α => insert i u) ↑V.powerset := by
    intro u hu v hv he
    have he' := congrArg (fun s : Finset α => s.erase i) he
    simpa only [erase_insert (notMem_mono (mem_powerset.mp hu) hi),
      erase_insert (notMem_mono (mem_powerset.mp hv) hi)] using he'
  have he : (univ : Finset (Finset α)) = (insert i V).powerset := by
    rw [show insert i V = univ from insert_erase (mem_univ _),powerset_univ]
  rw [he,powerset_insert,sum_union hd,sum_image hinj,sum_add_distrib]

theorem pivot_gain (h : ClosedMap C) {s : Finset α} {i j : α} (hi : i ∉ s) :
    (insert i s ∈ event C j ∧ i ∈ pv (event C j) (insert i s)) ↔ j ∈ gain C s i := by
  have ev (t : Finset α) : t ∈ event C j ↔ j ∉ t ∧ j ∈ C t := by
    rw [event, mem_filter, mem_powerset, subset_erase]
    simp
  rw [ev, pv, mem_filter, erase_insert hi, ev, gain, mem_sdiff]
  constructor
  · rintro ⟨⟨hn,hc⟩,_,hnc⟩
    have n := not_or.mp (mt mem_insert.mpr hn)
    exact ⟨hc,fun e => (mem_insert.mp e).elim n.1 (fun hj => hnc ⟨n.2,hj⟩)⟩
  · rintro ⟨hc,hn⟩
    have n := not_or.mp (mt mem_insert.mpr hn)
    exact ⟨⟨fun e => (mem_insert.mp e).elim n.1 (fun hj => n.2 (h.1 s hj)),hc⟩,
      mem_insert_self _ _,fun e => n.2 e.2⟩

/-- For a fixed pivot and a fixed consequence, reverse the deletion edge. -/
theorem pivot_edges (h : ClosedMap C) (w : Finset α → ℝ) (i j : α) :
    (∑ t ∈ event C j, if i ∈ pv (event C j) t then w t else 0) =
      ∑ s ∈ (univ.erase i).powerset, if j ∈ gain C s i then w (insert i s) else 0 := by
  calc
    _ = ∑ t : Finset α, if t ∈ event C j ∧ i ∈ pv (event C j) t then w t else 0 := by
      simp only [← sum_filter,← filter_filter,filter_mem_eq_inter,univ_inter]
    _ = _ := by
      rw [cube_sides i]
      refine sum_congr rfl fun s hs => ?_
      have hi := (subset_erase.mp (mem_powerset.mp hs)).2
      have no : i ∉ pv (event C j) s := fun e => hi (mem_filter.mp e).1
      simp only [pivot_gain h hi, no, and_false, ite_false,zero_add]

theorem pivot_swap (h : ClosedMap C) (w : Finset α → ℝ) (l : α → ℝ) :
    (∑ j : α, ∑ t ∈ event C j, w t * ∑ i ∈ pv (event C j) t, l i) =
      ∑ i : α, l i * ∑ s ∈ (univ.erase i).powerset, w (insert i s) * (gain C s i).card := by
  calc
    _ = ∑ j : α, ∑ i : α, l i *
        ∑ t ∈ event C j, if i ∈ pv (event C j) t then w t else 0 := by
      refine sum_congr rfl fun j _ => ?_
      simp only [mul_sum]
      rw [sum_comm (s := univ) (t := event C j)]
      refine sum_congr rfl fun t _ => ?_
      simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
      exact sum_congr rfl fun i _ => mul_comm _ _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum]
      simp only [pivot_edges h w i]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]

theorem score_bits (l : α → ℝ) (x : Finset α) :
    score l x = ∑ i : α, l i * (2 * bit x i - 1) := by
  simp only [score,mul_sub,mul_one,sum_sub_distrib]
  congr 1
  simp only [bit,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,
    ← sum_mul]
  exact mul_comm _ _

/-- The two sides of an edge contribute opposite signs unless the lower
endpoint already forces the added coordinate. -/
theorem score_edge (h : ClosedMap C) (w : Finset α → ℝ) (i : α) :
    (∑ s : Finset α, w s * (2 * bit (C s) i - 1)) =
      (2 * ∑ t ∈ event C i, w t) -
        (∑ s ∈ (univ.erase i).powerset, (w s - w (insert i s))) := by
  rw [cube_sides i,event,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  have hi : i ∈ C (insert i s) := h.1 _ (mem_insert_self _ _)
  by_cases hb : i ∈ C s <;> simp [bit,hi,hb] <;> ring

theorem expand_score (h : ClosedMap C) (w : Finset α → ℝ) (l : α → ℝ) :
    (∑ s : Finset α, w s * score l (C s)) =
      (∑ i : α, l i * ((2 * ∑ t ∈ event C i, w t) -
        (∑ s ∈ (univ.erase i).powerset, (w s - w (insert i s))))) := by
  simp only [score_bits, ← score_edge h w]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => mul_left_comm _ _ _

end Trigger
