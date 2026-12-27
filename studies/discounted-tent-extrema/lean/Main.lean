import Amplifier

/-! The pointwise growth dichotomy and exact coefficient stability radius. -/

noncomputable section
namespace Tent

variable {b : Weights} {r l u p d : ℝ}

theorem growth (hb : Envelope b r l u) (hp : UnitPt p) (hg : Regular p) :
    (Lower b r p ↔ r ≤ 1/2 ∨ Separated p) ∧
    (Upper b r p ↔ 1/2 ≤ r ∨ Separated p) := by
  constructor
  · constructor
    · intro hl
      rcases le_or_gt r (1/2) with hr|hr
      · exact Or.inl hr
      exact Or.inr (lower_forces hb hp hg hr hl)
    exact fun h => h.elim (lower_slow hb hp) (fun ha => (separated_both hb hp ha).1)
  constructor
  · intro hu
    rcases le_or_gt (1/2) r with hr|hr
    · exact Or.inl hr
    exact Or.inr (upper_forces hb hp hg hr hu)
  exact fun h => h.elim (upper_fast hb hp) (fun ha => (separated_both hb hp ha).2)

theorem two_sided (hb : Envelope b r l u) (hp : UnitPt p) (hg : Regular p) :
    (Lower b r p ∧ Upper b r p) ↔ r = 1/2 ∨ Separated p := by
  rw [(growth hb hp hg).1,(growth hb hp hg).2]
  constructor
  · rintro ⟨ha,hb'⟩
    exact (or_iff_not_imp_right.mpr fun h =>
      le_antisymm (ha.resolve_right h) (hb'.resolve_right h))
  rintro (he|he)
  · exact ⟨Or.inl he.le,Or.inl he.ge⟩
  exact ⟨Or.inr he,Or.inr he⟩

theorem stability (hr : Discount r) (hp : UnitPt p) (hg : Regular p) (hd : 0 < d) :
    Stable (base r) r p d ↔ d*r ≤ 2*r-1 := by
  refine ⟨stable_forces hr hp hg hd,?_⟩
  intro hm a ha x hx
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((abs_nonneg _).trans (sharp_margin hr hp hx ha hm)) hr.1)

theorem instability (hr : Discount r) (hp : UnitPt p) (hg : Regular p)
    (hd : 0 < d) (hc : 2*r-1 < d*r) :
    ∃ a, Box r d a ∧ ∃ x, UnitPt x ∧
      score (base r) p p + tilt a p < score (base r) p x + tilt a x := by
  have ht := mt (stability hr hp hg hd).mp hc.not_ge
  unfold Stable at ht
  push Not at ht
  exact ht

theorem fixed_clearance : Regular (2/3) ∧ Separated (2/3) := by
  have hh (i : ℕ) : orbit (2/3) i = 2/3 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [orbit,ih]; norm_num [fold]
  constructor
  · intro i; rw [hh,clearance]; norm_num
  exact ⟨2,fun i => by rw [hh,clearance]; norm_num⟩

theorem critical_contrast :
    ∀ p, UnitPt p → Regular p →
      Lower (base (1/2)) (1/2) p ∧ Upper (base (1/2)) (1/2) p ∧
        ∀ d > 0, ¬Stable (base (1/2)) (1/2) p d := by
  intro p hp hg
  have hr : Discount (1/2) := by constructor <;> norm_num
  obtain ⟨h₁,h₂⟩ := (two_sided (base_envelope hr) hp hg).mpr (Or.inl rfl)
  exact ⟨h₁,h₂,fun d hd h => by linarith [(stability hr hp hg hd).mp h]⟩

end Tent
