import Bottleneck

/-! Affine calibration in closed form and a quadratic-latency example. -/

noncomputable section
namespace Wardrop
variable {d : ℕ} {h l u t c p β : ℝ}

theorem affine_dual (x : ℝ) : dual 1 x = 1 - (x-2)^2/4 := by
  simp [dual,line,touch]
  ring

theorem affine_cross (hl : 0 < l) (hu : l < u) : Cross 1 l u (2/(l+u)) := by
  have h := add_pos hl (hl.trans hu)
  refine ⟨by positivity,?_,?_,?_⟩
  · push_cast
    field_simp
    linarith
  · push_cast
    field_simp
    linarith
  rw [affine_dual,affine_dual]
  field_simp
  ring

theorem affine_minimax (hb : Band h l u) :
    IsGreatest {β | ∃ t, Robust 1 h l u t β} (min h (1 - ((u-l)/(l+u))^2/4)) := by
  have hl := hb.2.2.1
  have hu := hb.2.2.2
  have hp := add_pos hl (hl.trans hu)
  have ht := minimax (by decide : 0 < 1) hb (affine_cross hl hu)
  rw [affine_dual] at ht
  convert ht using 3
  field_simp
  ring

theorem affine_gain (hb : Band h l u) (hh : 1 - ((u-l)/(l+u))^2/4 ≤ h) :
    Robust 1 h l u t (1 - ((u-l)/(l+u))^2/4) ↔ t = 2/(l+u) := by
  have hl := hb.2.2.1
  have hu := hb.2.2.2
  have hp := add_pos hl (hl.trans hu)
  have he : dual 1 (1+l*(2/(l+u))) = 1 - ((u-l)/(l+u))^2/4 := by
    rw [affine_dual]
    field_simp
    ring
  rw [← he] at hh ⊢
  exact gain_unique (by decide) hb (affine_cross hl hu) hh

theorem affine_plateau (hb : Band h l u) :
    Robust 1 h l u t h ↔ 0 ≤ t ∧ (l*t-1)^2 ≤ 4*(1-h) ∧ (u*t-1)^2 ≤ 4*(1-h) := by
  rw [plateau (by decide) hb, affine_dual, affine_dual]
  have he (x : ℝ) : h ≤ 1 - (1+x-2)^2/4 ↔ (x-1)^2 ≤ 4*(1-h) := by
    constructor <;> intro <;> linarith
  rw [he,he]

theorem quadratic_touch {x : ℝ} (hx : 0 ≤ x) : touch 2 (3*x^2) = x := by
  have h := touch_eq (d := 2) (by decide) (show 0 ≤ 3*x^2 by positivity)
  norm_num at h
  have h' := touch_nonneg 2 (show 0 ≤ 3*x^2 by positivity)
  nlinarith

theorem quadratic_example :
    IsGreatest {β | ∃ t, Robust 2 1 (47/196) (194/49) t β} (243/343) ∧
    ∀ t, Robust 2 1 (47/196) (194/49) t (243/343) ↔ t = 1 := by
  have hb : Band 1 (47/196) (194/49) := by unfold Band; norm_num
  have h₁ : dual 2 (1+47/196*1) = 243/343 := by
    rw [show (1:ℝ)+47/196*1 = 3*(9/14)^2 by norm_num,dual,quadratic_touch (by norm_num),line]
    norm_num
  have h₂ : dual 2 (1+194/49*1) = 243/343 := by
    rw [show (1:ℝ)+194/49*1 = 3*(9/7)^2 by norm_num,dual,quadratic_touch (by norm_num),line]
    norm_num
  have hc : Cross 2 (47/196) (194/49) 1 :=
    ⟨by norm_num,by norm_num,by norm_num,h₁.trans h₂.symm⟩
  have he := h₁.trans_le (show (243:ℝ)/343 ≤ 1 by norm_num)
  rw [← h₁]
  exact ⟨by simpa only [min_eq_right he] using minimax (by decide) hb hc,
    fun _ => gain_unique (by decide) hb hc he⟩

end Wardrop
