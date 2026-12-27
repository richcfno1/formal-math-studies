import Gain

/-! The minimax gain, its saturation regime, and quantitative one-sided losses. -/

noncomputable section
namespace Wardrop
variable {d : ℕ} {h l u t c p β : ℝ}

theorem cross_unique (hd : 0 < d) (hl : 0 < l) (hu : l < u)
    (hc : Cross d l u c) (ht : Cross d l u t) : c = t := by
  have H : ∀ x y : ℝ, Cross d l u x → Cross d l u y → ¬ x < y := by
    intro x y hx hy hxy
    have hl' : 0 ≤ 1+l*x := add_nonneg zero_le_one (mul_pos hl hx.1).le
    have h₁ := dual_up hd hl' (add_lt_add_right (mul_lt_mul_of_pos_left hxy hl) 1) hy.2.1
    have h₂ := dual_down hd hx.2.2.1
      (add_lt_add_right (mul_lt_mul_of_pos_left hxy (hl.trans hu)) 1)
    linarith only [h₁,h₂,hx.2.2.2,hy.2.2.2]
  exact le_antisymm (not_lt.mp (H _ _ ht hc)) (not_lt.mp (H _ _ hc ht))

theorem away_loss (hd : 0 < d) (hb : Band h l u) (hc : Cross d l u c)
    (hr : Robust d h l u t β) (hne : t ≠ c) : β < dual d (1+l*c) := by
  obtain ⟨p,hp,hp',_,hl,hu⟩ := (robust_iff hd hb hr.1).mp hr
  by_cases hL : p*(1+l*t) < 1+l*c
  · exact hl.trans_lt (dual_up hd (mul_nonneg hp.le (add_nonneg zero_le_one
      (mul_nonneg hb.2.2.1.le hr.1))) hL hc.2.1)
  have hU : 1+u*c < p*(1+u*t) :=
    lt_of_not_ge (fun h => hne (effective_pair hb hp' (le_of_not_gt hL) h))
  rw [hc.2.2.2]
  exact hu.trans_lt (dual_down hd hc.2.2.1 hU)

theorem gain_unique (hd : 0 < d) (hb : Band h l u) (hc : Cross d l u c)
    (hh : dual d (1+l*c) ≤ h) :
    Robust d h l u t (dual d (1+l*c)) ↔ t = c := by
  constructor
  · intro h
    by_contra hne
    exact (lt_irrefl _ (away_loss hd hb hc h hne))
  rintro rfl
  simpa only [min_eq_right hh] using balance_works hd hb hc

theorem minimax (hd : 0 < d) (hb : Band h l u) (hc : Cross d l u c) :
    IsGreatest {β | ∃ t, Robust d h l u t β} (min h (dual d (1+l*c))) := by
  refine ⟨⟨c,balance_works hd hb hc⟩,?_⟩
  rintro β ⟨t,hr⟩
  refine le_min (fixed_cap hd hb hr) ?_
  rcases eq_or_ne t c with rfl|hne
  · obtain ⟨p,hp,hp',_,hl,_⟩ := (robust_iff hd hb hr.1).mp hr
    have h₁ := add_nonneg zero_le_one (mul_nonneg hb.2.2.1.le hr.1)
    rcases (mul_le_of_le_one_left h₁ hp').eq_or_lt with he|hlt
    · exact hl.trans_eq (congrArg (dual d) he)
    exact hl.trans (dual_up hd (mul_nonneg hp.le h₁) hlt hc.2.1).le
  exact (away_loss hd hb hc hr hne).le

def lowSlope (d : ℕ) (l c : ℝ) := 1 - touch d (1+l*c)

def highSlope (d : ℕ) (u c : ℝ) := touch d (1+u*c) - 1

theorem slopes_positive (hd : 0 < d) (hl : 0 < l) (hu : l < u) (hc : Cross d l u c) :
    0 < lowSlope d l c ∧ 0 < highSlope d u c :=
  ⟨sub_pos.mpr (touch_lt hd (add_nonneg zero_le_one (mul_pos hl hc.1).le) hc.2.1),
    sub_pos.mpr (touch_gt hd (add_nonneg zero_le_one (mul_pos (hl.trans hu) hc.1).le) hc.2.2.1)⟩

theorem gain_stability (hd : 0 < d) (hb : Band h l u) (hc : Cross d l u c)
    (hr : Robust d h l u t β) :
    let v := lowSlope d l c
    let w := highSlope d u c
    let Δ := dual d (1+l*c) - β
    v*l*(c-t) ≤ Δ ∧ v*w*(u-l)*(t-c) ≤ (w*(1+u*t)+v*(1+l*t))*Δ := by
  intro v w Δ
  obtain ⟨p,hp,hp',_,hl,hu⟩ := (robust_iff hd hb hr.1).mp hr
  have hL := hb.2.2.1
  have hU := hL.trans hb.2.2.2
  have h₁ := add_nonneg zero_le_one (mul_nonneg hL.le hr.1)
  have h₂ := add_nonneg zero_le_one (mul_nonneg hU.le hr.1)
  have hs := slopes_positive hd hL hb.2.2.2 hc
  have hv : 0 < v := hs.1
  have hw : 0 < w := hs.2
  have hleft : v*((1+l*c)-p*(1+l*t)) ≤ Δ := by
    have h := hl.trans (dual_le (mul_nonneg hp.le h₁) (fun e => (hd.ne' e).elim)
      (touch_nonneg d (add_nonneg zero_le_one (mul_pos hL hc.1).le)))
    unfold Δ v lowSlope
    unfold dual line at *
    linarith only [h]
  have hright : w*(p*(1+u*t)-(1+u*c)) ≤ Δ := by
    have h := hu.trans (dual_le (mul_nonneg hp.le h₂) (fun e => (hd.ne' e).elim)
      (touch_nonneg d (add_nonneg zero_le_one (mul_pos hU hc.1).le)))
    unfold Δ w highSlope
    rw [hc.2.2.2]
    unfold dual line at *
    linarith only [h]
  constructor
  · linarith only [hleft,mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h₁ hp') hv.le]
  linarith only [mul_le_mul_of_nonneg_left hleft (mul_nonneg hw.le h₂),
    mul_le_mul_of_nonneg_left hright (mul_nonneg hv.le h₁)]

end Wardrop
