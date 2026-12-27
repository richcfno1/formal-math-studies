import Words
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Lump
open Finset

theorem split_gram (a b c : ℝ) (ha : 0 < a) :
    ∃ x y w : Vec, dot x x = a ∧ dot x y = b ∧ dot y y - dot w w = c := by
  let k := b / Real.sqrt a
  let d := c-k^2
  refine ⟨(Real.sqrt a,0), (k,(d+1)/2), (0,(d-1)/2), ?_, ?_, ?_⟩
  · simp [dot, Real.mul_self_sqrt ha.le]
  · simp [dot, k, mul_div_cancel₀ _ (Real.sqrt_pos_of_pos ha).ne']
  · unfold dot d
    ring

/-- Every prescribed difference with positive first entry is realized up to scale.
The second chain is exactly lumpable. -/
theorem realize (R : ℝ → ℝ → Prop) (a b c : ℝ) (ha : 0 < a) :
    ∃ (M N : Chain Site) (d : ℝ), Strict M ∧ Strict N ∧ 0 < d ∧ Lumpable N ∧
      energy M = d*a ∧
      (∀ s t, defect M s t - defect N s t = d * sample a b c s t) ∧
      ((∀ s t, Can R s t → sample a b c s t = 0) → Indistinguishable M N R) := by
  obtain ⟨x,y,w,hx,hxy,hy⟩ := split_gram a b c ha
  obtain ⟨r,hr,h,g⟩ := small x y (0,0) w
  have E (s t : ℝ) : profile x y s t - profile (0,0) w s t = sample a b c s t := by
    rw [profile, profile, ← sample_sub, hx, hxy, hy]
    simp [dot]
  refine ⟨model h, model g, factor r, h, g, ?_, ?_, ?_, ?_, ?_⟩
  · unfold factor
    positivity
  · rw [← energy_zero, model_energy]
    simp [dot]
  · rw [model_energy, hx]
  · intro s t
    rw [model_defect, model_defect, ← mul_sub, E]
  · intro hp
    apply all_words
    intro s t hs
    exact sub_eq_zero.mp ((E s t).trans (hp s t hs))

theorem sample_neg (a b c s t : ℝ) :
    sample (-a) (-b) (-c) s t = -sample a b c s t := by
  unfold sample
  ring

theorem missed {R : ℝ → ℝ → Prop} (h : ¬ Separates R) :
    ∃ a b c, 0 < a ∧ ∀ s t, Can R s t → sample a b c s t = 0 := by
  unfold Separates at h
  push Not at h
  obtain ⟨a,b,c,h,e⟩ := h
  rcases lt_or_gt_of_ne e with ha|ha
  · refine ⟨-a,-b,-c,neg_pos.mpr ha,?_⟩
    intro s t ht
    rw [sample_neg, h s t ht, neg_zero]
  · exact ⟨a,b,c,ha,h⟩

theorem invisible {R : ℝ → ℝ → Prop} (h : ¬ Separates R) :
    ∃ M N : Chain Site, Strict M ∧ Strict N ∧ ¬ Lumpable M ∧ Lumpable N ∧
      Indistinguishable M N R := by
  obtain ⟨a,b,c,ha,hc⟩ := missed h
  obtain ⟨M,N,d,hm,hn,hd,hl,he,_,hi⟩ := realize R a b c ha
  refine ⟨M,N,hm,hn,?_,hl,hi hc⟩
  rw [← energy_zero, he]
  exact (mul_pos hd ha).ne'

/-- Identification of a yes/no property and numerical recovery have the same criterion. -/
theorem identification (R : ℝ → ℝ → Prop) :
    Separates R ↔ ∀ {S T : Type} [Fintype S] [Fintype T] (M : Chain S) (N : Chain T),
      Indistinguishable M N R → (Lumpable M ↔ Lumpable N) := by
  constructor
  · intro S0 S T _ _ M N h
    rw [← energy_zero, ← energy_zero, recover M N S0 h]
  · intro h
    by_contra h0
    obtain ⟨M,N,_,_,hm,hn,hi⟩ := invisible h0
    exact hm ((h M N hi).mpr hn)

def Stable (R : ℝ → ℝ → Prop) (L : ℝ) :=
  ∀ {S T : Type} [Fintype S] [Fintype T] (M : Chain S) (N : Chain T) (e : ℝ),
    0 ≤ e → (∀ s t, Can R s t → |defect M s t - defect N s t| ≤ e) →
    |energy M - energy N| ≤ L*e

theorem obstruction {R : ℝ → ℝ → Prop} {L : ℝ} (hL : 0 ≤ L) (h : ¬ Bound R L) :
    ∃ (M N : Chain Site) (e : ℝ), Strict M ∧ Strict N ∧ ¬ Lumpable M ∧ Lumpable N ∧
      0 ≤ e ∧ (∀ s t, Can R s t → |defect M s t - defect N s t| ≤ e) ∧
      L*e < |energy M - energy N| := by
  unfold Bound at h
  push Not at h
  obtain ⟨a,b,c,e,he,hb,ha⟩ := h
  have hpos : 0 < |a| := lt_of_le_of_lt (mul_nonneg hL he) ha
  obtain ⟨u,v,hu⟩ : ∃ u v, ∀ s t, Can R s t → |sample |a| u v s t| ≤ e := by
    rcases le_total 0 a with h0|h0
    · rw [abs_of_nonneg h0]
      exact ⟨b,c,hb⟩
    · rw [abs_of_nonpos h0]
      exact ⟨-b,-c,fun s t ht => by rw [sample_neg, abs_neg]; exact hb s t ht⟩
  obtain ⟨M,N,d,hm,hn,hd,hl,hm0,hc,_⟩ := realize R |a| u v hpos
  refine ⟨M,N,d*e,hm,hn,?_,hl,mul_nonneg hd.le he,?_,?_⟩
  · rw [← energy_zero, hm0]
    exact (mul_pos hd hpos).ne'
  · intro s t ht
    rw [hc, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left (hu _ _ ht) hd.le
  · rw [hm0, (energy_zero N).mpr hl, sub_zero, abs_of_pos (mul_pos hd hpos), mul_left_comm]
    exact mul_lt_mul_of_pos_left ha hd

theorem stability (R : ℝ → ℝ → Prop) {L : ℝ} (hL : 0 ≤ L) :
    Stable R L ↔ Bound R L := by
  constructor
  · intro h
    by_contra h0
    obtain ⟨M,N,e,_,_,_,_,he,hb,ha⟩ := obstruction hL h0
    exact ha.not_ge (h M N e he hb)
  · intro hr S T _ _ M N _ he h
    exact stable M N hr he h

end Lump
