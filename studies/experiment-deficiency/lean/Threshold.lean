import Simulation

/-! One common list size is dual to the best simulators, even when ranks tie. -/
namespace RankRisk
open Finset
noncomputable section
variable {n : ℕ} {Y : Type} [Fintype Y]

def above (m : Fin n → ℝ) : Finset (Fin n) := univ.filter fun i => u n < m i

theorem deficiency_sum (m : Fin n → ℝ) :
    deficiency m = ∑ i ∈ above m, (m i - u n) := by
  rw [above, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  next h => exact max_eq_left (sub_nonneg.mpr h.le)
  next h => exact max_eq_right (sub_nonpos.mpr (le_of_not_gt h))

theorem subset_bound (m : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ i ∈ S, (m i - u n) ≤ deficiency m := by
  exact (sum_le_sum (s := S) fun i _ => le_max_left (m i - u n) 0).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _)

variable [NeZero n]

theorem flat_case {m : Fin n → ℝ} (hm : Prob m) (h : above m = ∅) :
    ∀ i, m i = u n := by
  have he (i : Fin n) (_ : i ∈ univ) : m i ≤ u n :=
    le_of_not_gt fun ht => (show i ∈ above m from mem_filter.mpr ⟨mem_univ _, ht⟩) |>
      fun hi => notMem_empty _ (h ▸ hi)
  exact fun i => (sum_eq_sum_iff_of_le he).mp (hm.2.trans flat_sum.symm) i (mem_univ _)

theorem pivot {m : Fin n → ℝ} (hm : Ranked m) :
    ∃ a b : Fin n, a ≤ b ∧ u n ≤ m a ∧ m b ≤ u n ∧
      (∀ i, u n ≤ m i → i ≤ a ∨ m a = u n) ∧
      (∀ i, m i ≤ u n → b ≤ i ∨ m b = u n) := by
  by_cases e : ∃ i, m i = u n
  · obtain ⟨i,hi⟩ := e
    exact ⟨i,i,le_rfl,hi.ge,hi.le,fun _ _ => Or.inr hi,fun _ _ => Or.inr hi⟩
  push Not at e
  have hh : ∃ i, u n < m i := by
    by_contra! h
    exact e 0 ((sum_eq_sum_iff_of_le (fun i _ => h i)).mp (hm.1.2.trans flat_sum.symm) 0 (mem_univ _))
  have hl : ∃ i, m i < u n := by
    by_contra! h
    exact e 0 ((sum_eq_sum_iff_of_le (fun i _ => h i)).mp (flat_sum.trans hm.1.2.symm) 0 (mem_univ _)).symm
  obtain ⟨a,ha,hmax⟩ := exists_max_image (above m) id
    (hh.imp fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩)
  obtain ⟨b,hb,hmin⟩ := exists_min_image (univ.filter fun i => m i < u n) id
    (hl.imp fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩)
  have hu := (mem_filter.mp ha).2
  have hv := (mem_filter.mp hb).2
  exact ⟨a,b,le_of_not_gt (fun he => (hu.trans_le (hm.2 he.le)).not_ge hv.le),hu.le,hv.le,
    fun i hi => Or.inl (hmax i (mem_filter.mpr ⟨mem_univ _,hi.lt_of_ne (e i).symm⟩)),
    fun i hi => Or.inl (hmin i (mem_filter.mpr ⟨mem_univ _,hi.lt_of_ne (e i)⟩))⟩

theorem threshold (E : Experiment n Y) : ∃ q, Prob q ∧ Bracket E q := by
  have hm := profile_ranked E
  have hu : 0 < u n := flat_pos
  have heq {i j : Fin n} (he : profile E i = profile E j) (hij : i ≤ j) (y : Y) :
      col E y j = col E y i :=
    (sum_eq_sum_iff_of_le (fun z _ => col_order E z hij)).mp he.symm y (mem_univ _)
  obtain ⟨a,b,hab,ha,hb,h1,h2⟩ := pivot hm
  have hs (k : Fin n) : (∑ y, col E y k / u n) = profile E k / u n :=
    (sum_div _ _ _).symm
  obtain ⟨q,hq,h⟩ := interpolate (a := fun y => col E y b / u n) (b := fun y => col E y a / u n)
    (fun y => div_nonneg (mul_nonneg (E.mass.1 y) ((E.ordered y).1.1 _)) hu.le)
    (fun y => div_le_div_of_nonneg_right (col_order E y hab) hu.le)
    (by rw [hs]; exact (div_le_one hu).mpr hb)
    (by rw [hs]; exact (one_le_div hu).mpr ha)
  refine ⟨q,hq,fun i y => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have hq' := (le_div_iff₀ hu).mp (h y).2
    rw [mul_comm]
    apply hq'.trans
    rcases le_total i a with he | he
    · exact col_order E y he
    have eq := (h1 i hi).resolve_left
    rcases he.eq_or_lt with rfl | hlt
    · exact le_rfl
    exact (heq (le_antisymm ((eq (not_le.mpr hlt)).le.trans hi) (hm.2 he)) he y).ge
  · have hq' := (div_le_iff₀ hu).mp (h y).1
    rw [mul_comm]
    apply le_trans _ hq'
    rcases le_total b i with he | he
    · exact col_order E y he
    rcases he.eq_or_lt with rfl | hlt
    · exact le_rfl
    have eq := (h2 i hi).resolve_left (not_le.mpr hlt)
    exact (heq (le_antisymm (hi.trans eq.ge) (hm.2 he)) he y).ge

theorem exact_simulator (E : Experiment n Y) :
    (∃ q, Prob q ∧ loss (joint E) q = deficiency (profile E)) ∧
    (∀ q, Prob q → deficiency (profile E) ≤ loss (joint E) q) := by
  obtain ⟨q,hq,h⟩ := threshold E
  exact ⟨⟨q,hq,(sim_eq E hq).mpr h⟩,fun _ h => sim_lower E h⟩

end
end RankRisk
