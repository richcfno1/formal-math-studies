import Cap

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock
variable {n k : ℕ} {s r w : ℝ} {x : Fin n → ℝ}

theorem tangent_sin {x y : ℝ} (hx : x ∈ Set.Icc 0 π) (hy : y ∈ Set.Icc 0 π) :
    sin y ≤ sin x + cos x * (y - x) := by
  rcases lt_trichotomy x y with h|rfl|h
  · have hh := strictConcaveOn_sin_Icc.concaveOn.slope_le_of_hasDerivAt hx hy h
      (hasDerivAt_sin x)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hh
    linarith
  · simp
  · have hh := strictConcaveOn_sin_Icc.concaveOn.le_slope_of_hasDerivAt hy hx h
      (hasDerivAt_sin x)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hh
    linarith

def chordSafe (s r : ℝ) := ∀ z ∈ Set.Icc (0 : ℝ) 1,
    sin (z * arcsin (2*r-s)) ≤ s-r+r*z

theorem mix_chord {p z : ℝ} (hp : p ∈ interval) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (he : (1-p)*z = p) (hs : s ≤ 1) (hr : 0 ≤ r) (hrs : r ≤ s) :
    0 ≤ mix s r p ↔ sin (z * arcsin (2*r-s)) ≤ s-r+r*z := by
  have hp' : p ≤ 1/2 := hp.2
  have h0 : 0 < 1-p := by linarith
  have hl : level 1 1 p s r = s-r+r*z := by
    have ht : (1-2*p)/(1-p) = 1-z := by
      rw [div_eq_iff h0.ne']
      linarith
    rw [level,ht]
    ring
  have ha : z * arcsin (2*r-s) ∈ Set.Icc (-(π/2)) (π/2) := by
    have h1 := mul_le_mul_of_nonneg_left (arcsin_le_pi_div_two (2*r-s)) hz.1
    have h2 := mul_le_mul_of_nonneg_left (neg_pi_div_two_le_arcsin (2*r-s)) hz.1
    constructor <;> nlinarith [hz.2,pi_pos]
  have hb : s-r+r*z ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [hz.1,hz.2]
  conv_rhs => rw [← le_arcsin_iff_sin_le ha hb, ← mul_le_mul_iff_right₀ h0, ← mul_assoc, he]
  rw [
    mix,value,hl,tip,show s - 2*r = -(2*r-s) by ring,arcsin_neg]
  constructor <;> intro h <;> linarith

theorem chord_test (hs : s ≤ 1) (hr : 0 ≤ r) (hrs : r ≤ s) :
    (∀ n : ℕ, 3 ≤ n → Robust n s r 0) ↔ chordSafe s r := by
  have he := all_sizes_test (d := 0) hs hr hrs
  simp only [mul_zero,abs_zero] at he
  rw [he]
  constructor
  · intro h z hz
    obtain ⟨hz0,hz1⟩ := hz
    have hd : 0 < 1 + z := by linarith
    have hp : z / (1+z) ∈ interval :=
      ⟨div_nonneg hz0 hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
    exact (mix_chord hp ⟨hz0,hz1⟩ (by field_simp; ring) hs hr hrs).mp (h _ hp)
  · intro h p hp
    have ⟨hp0,hp1⟩ : 0 ≤ p ∧ p ≤ 1/2 := hp
    have hd : 0 < 1-p := by linarith
    have hz : p / (1-p) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hp0 hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
    exact (mix_chord hp hz (mul_div_cancel₀ _ hd.ne') hs hr hrs).mpr (h _ hz)

def peak (s r : ℝ) :=
  if r < arcsin (2*r-s) then arccos (r / arcsin (2*r-s)) / arcsin (2*r-s) else 0

theorem peak_extremal {a : ℝ} (hr : 0 ≤ r) (ha : r < a) (hu : a ≤ π/2)
    (hb : sin a ≤ r) :
    let z := arccos (r/a) / a
    z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      sin (t*a) - r*t ≤ sin (z*a) - r*z := by
  have h := hr.trans_lt ha
  let x := arccos (r/a)
  have hx : 0 ≤ x := arccos_nonneg _
  have hx' : x ≤ π/2 := arccos_le_pi_div_two.mpr (div_nonneg hr h.le)
  have hcos : cos x = r/a := cos_arccos
    (by have := div_nonneg hr h.le; linarith) ((div_le_one h).mpr ha.le)
  have hxa : x ≤ a := by
    by_contra! h'
    have hh := cos_lt_cos_of_nonneg_of_le_pi h.le (by linarith [pi_pos]) h'
    rw [hcos, div_lt_iff₀ h] at hh
    have h0 := tangent_sin (show a ∈ Set.Icc 0 π from ⟨h.le,by linarith [pi_pos]⟩)
      (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    rw [sin_zero] at h0
    linarith
  refine ⟨⟨div_nonneg hx h.le,(div_le_one h).mpr hxa⟩,fun t ht => ?_⟩
  have hta : t*a ∈ Set.Icc 0 π :=
    ⟨mul_nonneg ht.1 h.le, by nlinarith [ht.2,pi_pos]⟩
  have hh := tangent_sin (show x ∈ Set.Icc 0 π from ⟨hx,by linarith [pi_pos]⟩) hta
  rw [hcos] at hh
  change _ ≤ sin (x/a*a) - r*(x/a)
  rw [div_mul_cancel₀ _ h.ne']
  field_simp at hh ⊢
  linarith


theorem universal_test (hs : s ≤ 1) (hr : 0 ≤ r) (hrs : r ≤ s) :
    (∀ n : ℕ, 3 ≤ n → Robust n s r 0) ↔
    sin (peak s r * arcsin (2*r-s)) ≤ s-r+r*peak s r := by
  rw [chord_test hs hr hrs,peak]
  split
  next ha =>
    have hb := sin_arcsin (x := 2*r-s) (by linarith) (by linarith)
    obtain ⟨hz,hmax⟩ := peak_extremal hr ha (arcsin_le_pi_div_two _) (by linarith)
    exact ⟨fun h => h _ hz, fun h t ht => by linarith only [h,hmax t ht]⟩
  next ha =>
    constructor
    · exact fun h => h 0 ⟨le_rfl,zero_le_one⟩
    · intro _ z hz
      rcases le_total 0 (z*arcsin (2*r-s)) with hp|hn
      · exact (sin_le hp).trans (by nlinarith [hz.1])
      · have hπ := neg_pi_div_two_le_arcsin (2*r-s)
        have hm := mul_le_mul_of_nonneg_left hπ hz.1
        have hl := sin_le_sin_of_le_of_le_pi_div_two
          (by nlinarith [hz.2, pi_pos]) (by linarith [pi_pos]) hn
        rw [sin_zero] at hl
        exact hl.trans (by nlinarith [hz.1])

end PhaseLock
