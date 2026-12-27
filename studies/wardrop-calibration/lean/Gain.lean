import Crossing

/-! A fixed gain works precisely when one multiplier passes three tests. -/
noncomputable section
namespace Wardrop
variable {d : ℕ} {h l u t c p β : ℝ}

def Band (h l u : ℝ) : Prop := 0 < h ∧ h ≤ 1 ∧ 0 < l ∧ l < u

def degrees (d : ℕ) (i : Bool × Bool) := if i.1 then d else 0

def multipliers (h l u t : ℝ) (i : Bool × Bool) :=
  if i.1 then 1 + (if i.2 then u else l)*t else if i.2 then h else 1

def Robust (d : ℕ) (h l u t β : ℝ) : Prop :=
  0 ≤ t ∧ Safe (degrees d) (multipliers h l u t) β

theorem band_catalog (hd : 0 < d) (hb : Band h l u) (ht : 0 ≤ t) :
    Catalog (degrees d) (multipliers h l u t) := by
  obtain ⟨hh,hH,hl,hu⟩ := hb
  have hu' := hl.trans hu
  refine ⟨?_,?_,(false,false),rfl,rfl⟩
  · rintro ⟨(_|_),(_|_)⟩ <;> simp [multipliers] <;> positivity
  rintro ⟨(_|_),(_|_)⟩ <;> simp [multipliers,degrees,hH,hd.ne']

theorem three_tests :
    Supports (degrees d) (multipliers h l u t) p β ↔
    0 < p ∧ p ≤ 1 ∧ β ≤ p*h ∧ β ≤ p ∧ β ≤ dual d (p*(1+l*t)) ∧ β ≤ dual d (p*(1+u*t)) := by
  constructor
  · rintro ⟨hp,hu',H⟩
    refine ⟨hp,hu',?_,?_,H (true,false),H (true,true)⟩
    · simpa [degrees,multipliers,dual_const] using H (false,true)
    simpa [degrees,multipliers,dual_const] using H (false,false)
  rintro ⟨hp,hu',hh,hp',hl,hU⟩
  refine ⟨hp,hu',?_⟩
  rintro ⟨(_|_),(_|_)⟩ <;> simp [degrees,multipliers,dual_const,hh,hp',hl,hU]

theorem robust_iff (hd : 0 < d) (hb : Band h l u) (ht : 0 ≤ t) :
    Robust d h l u t β ↔ ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      β ≤ p*h ∧ β ≤ dual d (p*(1+l*t)) ∧ β ≤ dual d (p*(1+u*t)) := by
  rw [Robust,and_iff_right ht,safe_iff (band_catalog hd hb ht)]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨hp₁,hp₂,hh,_,hl,hu⟩ := three_tests.mp hp
    exact ⟨p,hp₁,hp₂,hh,hl,hu⟩
  rintro ⟨p,hp₁,hp₂,hh,hl,hu⟩
  exact ⟨p,three_tests.mpr ⟨hp₁,hp₂,hh,hh.trans (mul_le_of_le_one_right hp₁.le hb.2.1),hl,hu⟩⟩

theorem fixed_cap (hd : 0 < d) (hb : Band h l u) (hr : Robust d h l u t β) : β ≤ h := by
  obtain ⟨p,_,hp,hh,_⟩ := (robust_iff hd hb hr.1).mp hr
  exact hh.trans (mul_le_of_le_one_left hb.1.le hp)

theorem plateau (hd : 0 < d) (hb : Band h l u) :
    Robust d h l u t h ↔ 0 ≤ t ∧ h ≤ dual d (1+l*t) ∧ h ≤ dual d (1+u*t) := by
  constructor
  · intro hr
    obtain ⟨p,_,hp,hh,h₁,h₂⟩ := (robust_iff hd hb hr.1).mp hr
    have he : p = 1 := hp.eq_of_not_lt (fun hlt => hh.not_gt (mul_lt_of_lt_one_left hb.1 hlt))
    exact ⟨hr.1,by simpa [he] using h₁,by simpa [he] using h₂⟩
  rintro ⟨ht,h₁,h₂⟩
  exact (robust_iff hd hb ht).mpr ⟨1,one_pos,le_rfl,by simp,by simpa,by simpa⟩

theorem balance_works (hd : 0 < d) (hb : Band h l u) (hc : Cross d l u c) :
    Robust d h l u c (min h (dual d (1+l*c))) := by
  rw [robust_iff hd hb hc.1.le]
  refine ⟨1,one_pos,le_rfl,?_,?_,?_⟩
  · simp
  · simp
  simpa only [one_mul] using (min_le_right h (dual d (1+l*c))).trans_eq hc.2.2.2

theorem effective_pair (hb : Band h l u) (hp : p ≤ 1)
    (hl : 1+l*c ≤ p*(1+l*t)) (hu : p*(1+u*t) ≤ 1+u*c) : t = c := by
  have hL := hb.2.2.1
  have hU := hb.2.2.2
  have h : (u-l)*(1-p) ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_left hl (hL.trans hU).le,mul_le_mul_of_nonneg_left hu hL.le]
  have he : p = 1 := le_antisymm hp
    (sub_nonpos.mp (nonpos_of_mul_nonpos_right h (sub_pos.mpr hU)))
  rw [he,one_mul] at hl hu
  exact le_antisymm ((mul_le_mul_iff_right₀ (hL.trans hU)).mp (le_of_add_le_add_left hu))
    ((mul_le_mul_iff_right₀ hL).mp (le_of_add_le_add_left hl))

end Wardrop
