import Stability

open Finset Real
open scoped Classical
noncomputable section
namespace Kinetic
variable {I : Type*} [Fintype I]
variable {s : Setup I} {P Q : I → ℝ} {W : I → Channel} {t : ℝ}

variable {p : Levels I} {R : ℝ}

theorem capped_envelope (h : Fits s W) (hr : 1 < R) (hc : Contrast R W)
    (hp : baseline p) (ht : 0 ≤ t) :
    production p s W t ≤ topCost s R t / normZ p s t ∧
      (production p s W t = topCost s R t / normZ p s t ↔
        ∀ i, left s W i = R * right s W i ∨ right s W i = R * left s W i) := by
  obtain ⟨P,Q,hP,hQ,rfl⟩ := parametrization.mp h
  have hh := production_upper s hr hP hQ ((contrast_iff s hr hP hQ).mp hc) ht
  rw [production, div_left_inj₀ (norm_pos s hp ht).ne', recover_left, recover_right]
  exact ⟨div_le_div_of_nonneg_right hh.1 (norm_pos s hp ht).le, hh.2⟩

theorem simultaneous_extrema (s : Setup I) (hn : 2 ≤ Fintype.card I)
    (hr : 1 < R) (p : Levels I) :
    ∃ W Z, Fits s W ∧ Fits s Z ∧ Contrast R W ∧ Contrast R Z ∧
    ∀ t, 0 ≤ t → production p s W t = floorCost s t / normZ p s t ∧
      production p s Z t = topCost s R t / normZ p s t := by
  obtain ⟨P,Q,hp,hq,hl,he⟩ := extremizers hn hr
  have hh : Limited R P P := by
    intro i
    have h := le_mul_of_one_le_left (hp.1 i).le hr.le
    exact ⟨h, h⟩
  refine ⟨_,_, build_fits s hp hp, build_fits s hp hq,
    (contrast_iff s hr hp hp).mpr hh, (contrast_iff s hr hp hq).mpr hl, fun t ht => ?_⟩
  rw [production, production, (curve_floor s hp hp ht).2.mpr rfl,
    (production_upper s hr hp hq hl ht).2.mpr he]
  exact ⟨rfl,rfl⟩

theorem two_readings (s : Setup I) (hn : 2 ≤ Fintype.card I)
    (hp : baseline p) (r₀ r₁ : ℝ) :
    (∃ W, Fits s W ∧ production p s W 0 = r₀ ∧ production p s W 1 = r₁) ↔
    feasible s (r₀ * normZ p s 0)
      (r₁ * normZ p s 1 - floorCost s 1 - r₀ * normZ p s 0) := by
  have hz : floorCost s 0 = 0 := by simp [floorCost, drive]
  constructor
  · rintro ⟨W,h,rfl,rfl⟩
    obtain ⟨U,V,hf,he⟩ := cost_necessary h
    rw [production, production, div_mul_cancel₀ _ (norm_pos s hp le_rfl).ne',
      div_mul_cancel₀ _ (norm_pos s hp zero_le_one).ne', he 0 le_rfl, he 1 zero_le_one]
    simpa [excessLine, hz, add_assoc] using hf
  · intro h
    obtain ⟨W,hw,he⟩ := cost_sufficient hn h
    refine ⟨W,hw,?_,?_⟩
    · rw [production, he 0 le_rfl, div_eq_iff (norm_pos s hp le_rfl).ne', excessLine, hz]
      ring
    · rw [production, he 1 zero_le_one, div_eq_iff (norm_pos s hp zero_le_one).ne', excessLine]
      ring


theorem observational_equivalence {Z : I → Channel} (hp : baseline p)
    (hw : Fits s W) (hz : Fits s Z) (h0 : production p s W 0 = production p s Z 0)
    (h1 : production p s W 1 = production p s Z 1) (ht : 0 ≤ t) :
    production p s W t = production p s Z t := by
  obtain ⟨U,V,_,he⟩ := cost_necessary hw
  obtain ⟨X,Y,_,hf⟩ := cost_necessary hz
  rw [production, production, div_left_inj₀ (norm_pos s hp le_rfl).ne',
    he 0 le_rfl, hf 0 le_rfl, excessLine, excessLine] at h0
  rw [production, production, div_left_inj₀ (norm_pos s hp zero_le_one).ne',
    he 1 zero_le_one, hf 1 zero_le_one, excessLine, excessLine] at h1
  have ha : U = X := by linarith only [h0]
  have hb : V = Y := by linarith only [h1, ha]
  rw [production, production, he t ht, hf t ht, ha, hb]

theorem all_drives (s : Setup I) (hn : 2 ≤ Fintype.card I)
    (hp : baseline p) (R : ℝ → ℝ) :
    (∃ W, Positive W ∧ Conserved s W 0 (density p s 0) ∧
      Conserved s W 1 (density p s 1) ∧
      ∀ t, 0 ≤ t → production p s W t = R t) ↔
    ∃ U V, feasible s U V ∧ ∀ t, 0 ≤ t → excessLine s U V t / normZ p s t = R t := by
  rw [← full_range p s hn R]
  constructor
  · rintro ⟨W,hw,h0,h1,h⟩
    exact ⟨W, two_tests.mpr ⟨hw, test_from_density hp le_rfl h0,
      test_from_density hp zero_le_one h1⟩, h⟩
  · rintro ⟨W,hw,h⟩
    exact ⟨W,hw.1,fit_stationary hw p le_rfl,fit_stationary hw p zero_le_one,h⟩

def exampleNet : Setup Bool :=
  ⟨1/2, 3/2, 1, fun _ => 1/2, by norm_num, by norm_num, by norm_num,
    fun _ => by norm_num⟩

def exampleMass : Levels Bool := ⟨1/4,1/4,fun _ => 1/4⟩

theorem four_states : baseline exampleMass ∧
    (∀ t, normZ exampleMass exampleNet t = 1 + t) ∧
    ∀ U V : ℝ, 0 < U → U / 2 < V → V < 3 * U / 2 →
      ∃ W, Fits exampleNet W ∧ ∀ t, 0 ≤ t →
        production exampleMass exampleNet W t = (t * log 3 + U + t * V) / (1 + t) := by
  have hz (t : ℝ) : normZ exampleMass exampleNet t = 1 + t := by
    simp [normZ, exampleMass, exampleNet, mass, profile, low, high, mid]
    ring
  refine ⟨by norm_num [baseline, exampleMass], hz, fun U V hu hl hh => ?_⟩
  have hf : feasible exampleNet U V := by
    right
    unfold exampleNet
    exact ⟨hu, by dsimp; linarith, by dsimp; linarith⟩
  obtain ⟨W,hW,h⟩ := cost_sufficient (by decide) hf
  refine ⟨W,hW,fun t ht => ?_⟩
  rw [production, h t ht, hz, excessLine, floorCost, drive_eq]
  norm_num [exampleNet, low, high]
  ring

end Kinetic
