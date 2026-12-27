import Jobs
/-! A rule equalizing the highest available residuals. A threshold
argument counts only work assigned below a specified floor. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

variable {j : Job ι} {h : List (Job ι)}

def draw (x : ι → ℝ) (j : Job ι) (t : ℝ) (i : ι) :=
  if i ∈ j.E then max 0 (x i - t) else 0

omit [Fintype ι] in
theorem draw_pos (x : ι → ℝ) (j : Job ι) (t : ℝ) (i : ι) : 0 ≤ draw x j t i := by
  unfold draw
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem cut_exists (x : ι → ℝ) (j : Job ι) :
    ∃ t, total (draw x j t) = j.work := by
  obtain ⟨i,hi,hm⟩ := j.E.exists_max_image x j.available
  have hc : Continuous (fun t => total (draw x j t)) := by
    unfold total amt
    refine continuous_finsetSum (f := fun i t => draw x j t i) univ ?_
    intro k _
    unfold draw
    by_cases hk : k ∈ j.E
    · simp only [ite_eq_left hk]
      fun_prop
    · simp only [ite_eq_right hk]
      exact continuous_const
  have hl : j.work ≤ total (draw x j (x i - j.work)) := by
    apply le_trans _ (single_le_sum (fun k _ => draw_pos x j (x i - j.work) k) (mem_univ i))
    rw [draw,ite_eq_left hi,sub_sub_cancel]
    exact le_max_right _ _
  have hu : total (draw x j (x i)) ≤ j.work := by
    apply le_trans _ j.pos
    apply sum_nonpos
    intro k _
    rw [draw]
    split
    · exact max_le le_rfl (sub_nonpos.mpr (hm _ ‹_›))
    · exact le_rfl
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (sub_le_self _ j.pos) hc.continuousOn
    (show j.work ∈ _ from ⟨hu,hl⟩)
  exact ⟨t,ht⟩

def cut (x : ι → ℝ) (j : Job ι) := Classical.choose (cut_exists x j)

def takeWork (x : ι → ℝ) (j : Job ι) := draw x j (cut x j)

theorem work_valid (x : ι → ℝ) (j : Job ι) : Valid j (takeWork x j) :=
  ⟨draw_pos _ _ _,fun _ hi => ite_eq_right hi,Classical.choose_spec (cut_exists x j)⟩

def state (a : ι → ℝ) : List (Job ι) → ι → ℝ
  | [] => a
  | j :: h => fun i => state a h i - takeWork (state a h) j i

def water (a : ι → ℝ) : Rule ι where
  split := fun h => takeWork (state a h)
  valid := fun _ => work_valid _

theorem state_eq (a : ι → ℝ) (h : List (Job ι)) : residual (water a) a h = state a h := by
  induction h with
  | nil => rfl
  | cons j h ih =>
    funext i
    rw [residual,state,ih]
    rfl

theorem state_step (a : ι → ℝ) (h : List (Job ι)) (j : Job ι) (i : ι) :
    state a (j :: h) i ≤ state a h i := sub_le_self _ ((work_valid _ j).pos _)

theorem state_cap (hi : i ∈ j.E) :
    state a (j :: h) i ≤ cut (state a h) j := by
  simp only [state,takeWork,draw]
  rw [ite_eq_left hi]
  exact sub_le_comm.mp (le_max_right _ _)

theorem charge (a : ι → ℝ) (h : List (Job ι)) (j : Job ι) (t : ℝ) :
    deficit (state a (j :: h)) t ≤ deficit (state a h) t + j.work := by
  have he := (work_valid (state a h) j).exact_work
  rw [← he,deficit,deficit,total,amt,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [state]
  have hp := (work_valid (state a h) j).pos i
  exact max_le (add_nonneg (le_max_left _ _) hp)
    (by linarith only [le_max_right 0 (t-state a h i)])

theorem no_charge (hu : t ≤ cut (state a h) j) :
    deficit (state a (j :: h)) t = deficit (state a h) t := by
  refine sum_congr rfl fun i _ => ?_
  simp only [state,takeWork,draw]
  by_cases hi : i ∈ j.E
  · rw [ite_eq_left hi]
    rcases le_total (state a h i) (cut (state a h) j) with hl | hl
    · rw [max_eq_left (sub_nonpos.mpr hl),sub_zero]
    · rw [max_eq_right (sub_nonneg.mpr hl),sub_sub_cancel,
        max_eq_left (sub_nonpos.mpr hu),max_eq_left (sub_nonpos.mpr (hu.trans hl))]
  · rw [ite_eq_right hi,sub_zero]

theorem deficit_charge (a : ι → ℝ) (h : List (Job ι)) (S : Finset ι) (t : ℝ)
    (outside : ∀ i ∉ S, t ≤ state a h i) :
    deficit (state a h) t ≤ deficit a t + pressure S h := by
  induction h with
  | nil => simp [state,pressure]
  | cons j h ih =>
    have hv := ih (fun i hi => (outside i hi).trans (state_step a h j i))
    rw [pressure,← add_assoc]
    split
    · exact (charge a h j t).trans (add_le_add_left hv _)
    · rename_i hn
      obtain ⟨i,hi,ho⟩ := not_subset.mp hn
      rw [no_charge ((outside i ho).trans (state_cap hi)),add_zero]
      exact hv

end Reserve
