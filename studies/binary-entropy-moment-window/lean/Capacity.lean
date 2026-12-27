import SymmetricChannel

/-! A sharp transition for the cost of restricting the output alphabet. -/
open Set
noncomputable section
namespace Moment
variable {W : Window} {κ z : ℝ} {f : ℝ → ℝ} {M : Law}

theorem global_defects (hf : Control W f κ) {s : ℝ} (h : Apex W f z)
    (hs : FloorAt W f s) (hm : Fits W M) :
    low W f s + κ*avg M (pinned W s) ≤ avg M f ∧
      avg M f + κ*avg M (square W z) ≤ high W f z := by
  have h' := slice_of_fit hm
  rw [distance_low h',distance_high h']
  constructor
  · linarith only [lower_global hf hs h']
  linarith only [upper_global hf h h']

theorem floor_two (hf : Control W f κ) (h : FloorAt W f z) :
    realizes W f 2 (low W f z) ↔ z = left W ∨ z = right W := by
  obtain ⟨r,hr⟩ := (apex_unique hf).exists
  constructor
  · intro h'
    have he := ((two_range hf hr _).mp h').1
    have hh : ∀ y ∈ band W, low W f z ≤ low W f y := h.best
    unfold threshold at he
    rcases le_total (high W f (left W)) (high W f (right W)) with hs|hs
    · rw [min_eq_left hs,close_left] at he
      exact .inl ((floor_unique hf).unique h ⟨left_mem_Icc.mpr (separated W).le,fun i hi => he.trans (hh i hi)⟩)
    rw [min_eq_right hs,close_right] at he
    exact .inr ((floor_unique hf).unique h ⟨right_mem_Icc.mpr (separated W).le,fun i hi => he.trans (hh i hi)⟩)
  intro hn
  refine ⟨_,(gauss_slice h.mem).toFits,(size_gauss _ _).le,?_⟩
  change high W f z = _
  rcases hn with rfl|rfl
  · exact close_left _ _
  exact close_right _ _

theorem clip_edge (W : Window) :
    (clipped W = left W ∨ clipped W = right W) ↔
    2*W.v ≤ W.a*(W.b-W.a) ∨ 2*W.v ≤ W.b*(W.a-W.b) := by
  have l : centerSkew W ≤ left W ↔ 2*W.v ≤ W.a*(W.b-W.a) := by
    have h := mid_offset W (left W)
    rw [mid_left] at h
    have h' : centerSkew W ≤ left W ↔ 2*(W.v/W.a) ≤ W.b-W.a := by
      constructor
      · intro hp
        exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (h.symm ▸
          mul_nonpos_of_nonneg_of_nonpos (by linarith [W.pv]) (sub_nonpos.mpr hp)) (slack_pos W))
      intro hp
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (h ▸
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) (slack_pos W).le) (by linarith [W.pv]))
    rw [h',← mul_div_assoc,div_le_iff₀ W.pa,mul_comm _ W.a]
  have r : right W ≤ centerSkew W ↔ 2*W.v ≤ W.b*(W.a-W.b) := by
    have h := mid_offset W (right W)
    rw [mid_right] at h
    have h' : right W ≤ centerSkew W ↔ W.b-W.a ≤ 2* -(W.v/W.b) := by
      constructor
      · intro hp
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (h.symm ▸
          mul_nonneg (by linarith [W.pv]) (sub_nonneg.mpr hp)) (slack_pos W))
      intro hp
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h ▸
        mul_nonneg (sub_nonneg.mpr hp) (slack_pos W).le) (by linarith [W.pv]))
    rw [h',mul_neg,le_neg,← mul_div_assoc,div_le_iff₀ W.pb]
    ring_nf
  rw [← l,← r]
  unfold clipped
  constructor
  · contrapose!
    rintro ⟨hl,hr⟩
    rw [min_eq_right hr.le,max_eq_right hl.le]
    exact ⟨hl.ne',hr.ne⟩
  rintro (hl|hr)
  · exact Or.inl (max_eq_left ((min_le_right _ _).trans hl))
  rw [min_eq_left hr,max_eq_right (separated W).le]
  exact Or.inr rfl
end Moment
