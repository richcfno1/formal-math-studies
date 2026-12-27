import Score

/-! A complete three-coordinate obstruction, on the whole real cube. -/

noncomputable section
namespace MVRepair
open Set
open scoped Classical

abbrev Trio := Option Bool

def total (x : Vote Trio) : ℝ := x none + x (some false) + x (some true)

def panel (e : ℝ) : Rule Trio := fun x => score e (total x)

variable {e : ℝ} {x y : Vote Trio}

theorem total_range (hx : Good x) : 0 ≤ total x ∧ total x ≤ 3 := by
  unfold total
  have h := hx none
  have i := hx (some false)
  have j := hx (some true)
  constructor <;> linarith

theorem total_le (h : ∀ i, x i ≤ y i) : total x ≤ total y :=
  add_le_add (add_le_add (h _) (h _)) (h _)

theorem total_strict (h : ∀ i, x i ≤ y i) (he : total x = total y) : x = y := by
  have hh := h none
  have hi := h (some false)
  have hj := h (some true)
  unfold total at he
  funext i
  rcases i with _|(_|_) <;> linarith

theorem total_neg (x : Vote Trio) : total (flipV x) = 3 - total x := by
  unfold total flipV
  ring

theorem coordinate_left (hx : Good x) (hy : Good y) (i : Trio) :
    x i ≤ plusV x y i := le_min (hx i).2 (le_add_of_nonneg_right (hy i).1)

theorem coordinate_right (hx : Good x) (hy : Good y) (i : Trio) :
    y i ≤ plusV x y i := le_min (hy i).2 (le_add_of_nonneg_left (hx i).1)

theorem total_plus (x y : Vote Trio) : total (plusV x y) ≤ total x + total y := by
  have ht (i : Trio) : plusV x y i ≤ x i + y i := min_le_right _ _
  unfold total
  linarith only [ht none,ht (some false),ht (some true)]

theorem tie_break (hx : Good x) (hy : Good y) (ha : total x = 3/2) (hb : total y = 3/2) :
    3/2 < total (plusV x y) := by
  by_contra! hc
  have h₁ := total_le (coordinate_left hx hy)
  have h₂ := total_le (coordinate_right hx hy)
  have hx' := total_strict (coordinate_left hx hy) (by linarith)
  have hy' := total_strict (coordinate_right hx hy) (by linarith)
  have he : x = y := hx'.trans hy'.symm
  have hh (i : Trio) : x i = 0 ∨ x i = 1 := by
    have hk := congrFun hx' i
    rw [← he] at hk
    unfold plusV at hk
    rcases le_total 1 (x i + x i) with h|h
    · rw [min_eq_left h] at hk
      exact Or.inr hk
    rw [min_eq_right h] at hk
    exact Or.inl (by linarith)
  unfold total at ha
  rcases hh none with h|h <;> rcases hh (some false) with i|i <;>
    rcases hh (some true) with j|j <;> linarith

theorem panel_approx (he : 0 ≤ e) (hk : e ≤ 1/4) : Approx (panel e) (1-3*e) := by
  refine ⟨by linarith,by simp [panel,total,score_zero],
    fun _ hx => score_range he hk (total_range hx).1 (total_range hx).2,?_,?_⟩
  · intro x hx
    rw [panel,total_neg,panel,score_flip (total_range hx).1 (total_range hx).2]
  intro x y hx hy
  have ht := total_le (coordinate_left hx hy)
  have hs := total_le (coordinate_right hx hy)
  have hg := total_plus x y
  have hm := (total_range (good_plus hx hy)).2
  have hr := score_range he hk (total_range hx).1 (total_range hx).2
  have hj := score_range he hk (total_range hy).1 (total_range hy).2
  unfold panel
  rcases (total_range hx).1.eq_or_lt with ha|ha
  · rw [show total (plusV x y) = total y by linarith,← ha,score_zero,zero_add,
      min_eq_right hj.2,sub_self,abs_zero]
    linarith
  rcases (total_range hy).1.eq_or_lt with hb|hb
  · rw [show total (plusV x y) = total x by linarith,← hb,score_zero,add_zero,
      min_eq_right hr.2,sub_self,abs_zero]
    linarith
  exact abs_le.mpr ⟨score_lower he hk ha hb ht hs hm (tie_break hx hy),
    score_upper he hk ha hb ht hs hm hg⟩

theorem panel_single (e : ℝ) (i : Trio) : panel e (mark {i}) = e := by
  unfold panel
  apply score_bottom <;> rcases i with _|(_|_) <;> norm_num [total,mark]

theorem panel_split (he : 0 ≤ e) : Split (panel e) e := by
  intro A
  have hm : total (mark A) = 0 ∨ total (mark A) = 1 ∨
      total (mark A) = 2 ∨ total (mark A) = 3 := by
    by_cases ha : none ∈ A <;> by_cases hb : some false ∈ A <;>
      by_cases hc : some true ∈ A <;> norm_num [total,mark,ha,hb,hc]
  unfold panel
  rcases hm with h|h|h|h <;> rw [h] <;> norm_num [score] <;> first | left; linarith | right; linarith

theorem panel_triple (e : ℝ) : Triple (panel e) e := by
  refine ⟨{none},{some false},{some true},?_,by simp,by simp,by simp,
    (panel_single _ _).le,(panel_single _ _).le,(panel_single _ _).le⟩
  ext i
  rcases i with _|(_|_) <;> simp

end MVRepair
