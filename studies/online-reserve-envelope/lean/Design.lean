import Capacity
/-! An ex ante reserve allocation within a box and a total budget.
One clamped design optimizes all deficit thresholds simultaneously. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

variable {l u' : ι → ℝ} {B : ℝ}

structure Design (l u : ι → ℝ) (B : ℝ) (a : ι → ℝ) : Prop where
  lo : ∀ i, l i ≤ a i
  hi : ∀ i, a i ≤ u i
  sum : total a = B

def clamp (l u : ι → ℝ) (w : ℝ) (i : ι) := max (l i) (min w (u i))

theorem clamp_exists [Nonempty ι] (hlu : ∀ i, l i ≤ u' i)
    (hlo : total l ≤ B) (hhi : B ≤ total u') :
    ∃ w, Design l u' B (clamp l u' w) := by
  obtain ⟨i,_,hl⟩ := univ.exists_min_image l univ_nonempty
  obtain ⟨j,_,hu⟩ := univ.exists_max_image u' univ_nonempty
  have hc : Continuous (fun t => total (clamp l u' t)) := by
    unfold total amt
    refine continuous_finsetSum (f := fun k t => clamp l u' t k) univ ?_
    intro k _
    unfold clamp
    fun_prop
  have he : clamp l u' (l i) = l := funext fun k =>
    max_eq_left ((min_le_left _ _).trans (hl k (mem_univ _)))
  have hf : clamp l u' (u' j) = u' := by
    funext k
    rw [clamp,min_eq_right (hu _ (mem_univ _)),max_eq_right (hlu k)]
  have hv := (hlu i).trans (hu _ (mem_univ i))
  obtain ⟨w,_,hw⟩ := intermediate_value_Icc hv hc.continuousOn
    (show B ∈ Set.Icc (total (clamp l u' (l i))) (total (clamp l u' (u' j))) by
      rw [he,hf]; exact ⟨hlo,hhi⟩)
  exact ⟨w,fun _ => le_max_left _ _,fun k => max_le (hlu k) (min_le_right _ _),hw⟩

theorem below_clamp (hx : Design l u' B x) (ht : t ≤ w) (i : ι) :
    max 0 (t-clamp l u' w i) ≤ max 0 (t-x i) := by
  rcases le_total (u' i) t with h|h
  · rw [clamp,min_eq_right (h.trans ht)]
    exact max_le_max le_rfl (sub_le_sub_left ((hx.hi i).trans (le_max_right _ _)) _)
  · exact max_le (le_max_left _ _) ((sub_nonpos.mpr
      ((le_min ht h).trans (le_max_right _ _))).trans (le_max_left _ _))

theorem above_clamp (hx : Design l u' B x) (ht : w ≤ t) (i : ι) :
    max t (clamp l u' w i) ≤ max t (x i) := by
  apply max_le (le_max_left _ _)
  exact max_le ((hx.lo i).trans (le_max_right _ _))
    (((min_le_left _ _).trans ht).trans (le_max_left _ _))

theorem deficit_total (a : ι → ℝ) (t : ℝ) :
    deficit a t + total a = ∑ i, max t (a i) := by
  rw [deficit,total,amt,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← max_add_add_right,sub_add_cancel,zero_add,max_comm]

theorem clamp_le (ha : Design l u' B (clamp l u' w)) (hx : Design l u' B x) (t : ℝ) :
    deficit (clamp l u' w) t ≤ deficit x t := by
  rcases le_total t w with h|h
  · exact sum_le_sum fun _ _ => below_clamp hx h _
  · have he := sum_le_sum (s := univ) fun i _ => above_clamp hx h i
    rw [← deficit_total,← deficit_total,ha.sum,hx.sum] at he
    exact le_of_add_le_add_right he

theorem clamp_best (ha : Design l u' B (clamp l u' w)) (hx : Design l u' B x)
    (hb : Profile β) (t : ℝ) :
    envelope (clamp l u' w) β t ≤ envelope x β t :=
  dominance hb (hx.sum.trans ha.sum.symm).le (clamp_le ha hx) t

theorem below_equal (hx : Design l u' B x) (ht : t ≤ w) :
    deficit (clamp l u' w) t = deficit x t ↔ ∀ i, min t (u' i) ≤ x i := by
  constructor
  · intro he i
    have hv := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => below_clamp hx ht j)).mp
      he i (mem_univ _)
    have hl : min t (u' i) ≤ clamp l u' w i :=
      (min_le_min_right _ ht).trans (le_max_right _ _)
    have hm := min_le_left t (u' i)
    have hu := (le_max_right 0 (t-x i)).trans_eq hv.symm
    rcases max_choice 0 (t-clamp l u' w i) with h|h <;> linarith
  · intro h
    refine sum_congr rfl fun i _ => le_antisymm (below_clamp hx ht i) ?_
    apply max_le (le_max_left _ _)
    rcases le_total t (u' i) with hl | hl
    · have hu := h i
      rw [min_eq_left hl] at hu
      exact (sub_nonpos.mpr hu).trans (le_max_left _ _)
    · have hu := h i
      rw [min_eq_right hl] at hu
      rw [clamp,min_eq_right (hl.trans ht),max_eq_right ((hx.lo i).trans (hx.hi i))]
      exact (sub_le_sub_left hu _).trans (le_max_right _ _)

theorem above_equal (ha : Design l u' B (clamp l u' w)) (hx : Design l u' B x)
    (ht : w ≤ t) : deficit (clamp l u' w) t = deficit x t ↔ ∀ i, x i ≤ max t (l i) := by
  rw [← add_left_inj B,← ha.sum,deficit_total,ha.sum,← hx.sum,deficit_total]
  constructor
  · intro he i
    have hv := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => above_clamp hx ht j)).mp
      he i (mem_univ _)
    exact (le_max_right _ _).trans (hv.symm.le.trans
      (max_le (le_max_left _ _) (max_le (le_max_right _ _)
        (((min_le_left _ _).trans ht).trans (le_max_left _ _)))))
  · intro h
    refine sum_congr rfl fun i _ => le_antisymm (above_clamp hx ht i) ?_
    exact max_le (le_max_left _ _) ((h i).trans
      (max_le_max le_rfl (le_max_left _ _)))

theorem clamp_interchangeable (ha : Design l u' B (clamp l u' w))
    (hx : Design l u' B x) (hb : Profile β) :
    (∀ t, envelope (clamp l u' w) β t = envelope x β t) ↔
      ∀ k < Fintype.card ι,
        let v := height (clamp l u' w) β k
        (v ≤ w → ∀ i, min v (u' i) ≤ x i) ∧
        (w ≤ v → ∀ i, x i ≤ max v (l i)) := by
  rw [same_deficits_iff hb (hx.sum.trans ha.sum.symm) (clamp_le ha hx)]
  constructor
  · intro h k hk
    exact ⟨fun hv => (below_equal hx hv).mp (h k hk),
      fun hv => (above_equal ha hx hv).mp (h k hk)⟩
  · intro h k hk
    rcases le_total (height (clamp l u' w) β k) w with hv|hv
    · exact (below_equal hx hv).mpr ((h k hk).1 hv)
    · exact (above_equal ha hx hv).mpr ((h k hk).2 hv)

/-- Only the closest knot on either side of the clamp matters. Empty
sides need no restriction. -/
theorem two_knot_test (ha : Design l u' B (clamp l u' w)) (hb : Profile β) :
    ∃ K : Finset ℕ, K.card ≤ 2 ∧ (∀ k ∈ K, k < Fintype.card ι) ∧
    ∀ x, Design l u' B x →
      ((∀ t, envelope (clamp l u' w) β t = envelope x β t) ↔
        ∀ k ∈ K, let v := height (clamp l u' w) β k
        (v ≤ w → ∀ i, min v (u' i) ≤ x i) ∧
        (w ≤ v → ∀ i, x i ≤ max v (l i))) := by
  let f := height (clamp l u' w) β
  let M := range (Fintype.card ι)
  have left : ∃ C : Finset ℕ, C.card ≤ 1 ∧ C ⊆ M ∧
      ∀ k ∈ M, f k ≤ w → ∃ j ∈ C, f k ≤ f j ∧ f j ≤ w := by
    let N := M.filter (fun i => f i ≤ w)
    by_cases h : N.Nonempty
    · obtain ⟨j,hj,he⟩ := exists_max_image N f h
      obtain ⟨hm,hw⟩ := mem_filter.mp hj
      exact ⟨{j},by simp,singleton_subset_iff.mpr hm,
        fun k hk h => ⟨j,mem_singleton_self _,he k (mem_filter.mpr ⟨hk,h⟩),hw⟩⟩
    · exact ⟨∅,by simp,empty_subset _,fun k hk h' =>
        (h ⟨k,mem_filter.mpr ⟨hk,h'⟩⟩).elim⟩
  have right : ∃ C : Finset ℕ, C.card ≤ 1 ∧ C ⊆ M ∧
      ∀ k ∈ M, w ≤ f k → ∃ j ∈ C, w ≤ f j ∧ f j ≤ f k := by
    let N := M.filter (fun i => w ≤ f i)
    by_cases h : N.Nonempty
    · obtain ⟨j,hj,he⟩ := exists_min_image N f h
      obtain ⟨hm,hw⟩ := mem_filter.mp hj
      exact ⟨{j},by simp,singleton_subset_iff.mpr hm,
        fun k hk h => ⟨j,mem_singleton_self _,hw,he k (mem_filter.mpr ⟨hk,h⟩)⟩⟩
    · exact ⟨∅,by simp,empty_subset _,fun k hk h' =>
        (h ⟨k,mem_filter.mpr ⟨hk,h'⟩⟩).elim⟩
  obtain ⟨C,hc,hm,hleft⟩ := left
  obtain ⟨D,hd,hn,hright⟩ := right
  have hs := union_subset hm hn
  refine ⟨C ∪ D,(card_union_le C D).trans (by omega),fun _ h => mem_range.mp (hs h),
    fun x hx => ?_⟩
  rw [clamp_interchangeable ha hx hb]
  refine ⟨fun h k hk => h k (mem_range.mp (hs hk)),fun h k hk => ⟨?_,?_⟩⟩
  · intro ht i
    obtain ⟨j,hj,hu,hv⟩ := hleft k (mem_range.mpr hk) ht
    exact (min_le_min_right _ hu).trans ((h j (mem_union_left _ hj)).1 hv i)
  · intro ht i
    obtain ⟨j,hj,hu,hv⟩ := hright k (mem_range.mpr hk) ht
    exact ((h j (mem_union_right _ hj)).2 hu i).trans (max_le_max hv le_rfl)

end Reserve
