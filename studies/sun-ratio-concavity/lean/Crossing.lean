import Journal
namespace Sun.Poly
noncomputable section

theorem val_cont (p : P) : Continuous (fun t => val t p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

theorem val_mono (p : P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    val s p ≤ val t p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [val,val]
    exact add_le_add le_rfl (mul_le_mul hst ih (val_nn hs p) (hs.trans hst))

theorem low (p : P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    val t p * s^p.length ≤ val s p * t^p.length := by
  induction p with
  | nil => simp [val]
  | cons a p ih =>
    rw [val,val,List.length_cons]
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst (p.length+1)) (Nat.cast_nonneg (α:=ℝ) a)
    have ht := hs.trans hst
    linear_combination hp + (s*t)*ih

theorem low_strict {a : ℕ} (ha : 0 < a) (p : P) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    val t (a::p) * s^(p.length+1) < val s (a::p) * t^(p.length+1) := by
  rw [val,val]
  have hp := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hst hs (show p.length+1 ≠ 0 by omega))
    (show (0:ℝ)<a by exact_mod_cast ha)
  have ht := hs.trans hst.le
  linear_combination hp + (s*t)*low p hs hst.le

def sep (a : ℕ) (p q : P) (t : ℝ) := t^(p.length+1)*val t q - val t (a::p)

theorem single_cross {a : ℕ} (ha : 0 < a) (p q : P) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (h : 0 ≤ sep a p q s) : 0 < sep a p q t := by
  have ht := hs.trans hst.le
  have hu : 0 < s := by
    by_contra! hq
    have he := le_antisymm hq hs
    simp [he,sep,val] at h
    omega
  apply pos_of_mul_pos_left _ (pow_nonneg hs (p.length+1))
  unfold sep at h ⊢
  linear_combination low_strict ha p hs hst + t^(p.length+1)*h +
    (s^(p.length+1)*t^(p.length+1))*val_mono q hs hst.le

def Cut (i : ℕ) (a b : ℝ) : Prop :=
  ∃ u : ℝ, a < u ∧ u < b ∧ gap u i = 0 ∧
    (∀ x : ℝ, 1 ≤ x → x < u → gap x i < 0) ∧
    (∀ x : ℝ, u < x → 0 < gap x i)

theorem root {a : ℕ} (ha : 0 < a) (p q : P) (i : ℕ)
    (id : ∀ t : ℝ, gap (1+t) i = sep a p q t)
    (l r : ℝ) (hl : 0 ≤ l) (hr : l ≤ r) (fl : sep a p q l < 0) (fr : 0 < sep a p q r) :
    Cut i (1+l) (1+r) := by
  have hc : Continuous (sep a p q) :=
    ((continuous_id.pow _).mul (val_cont q)).sub (val_cont (a::p))
  obtain ⟨u,⟨hu,hv⟩,he⟩ := intermediate_value_Icc hr hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨fl.le,fr.le⟩)
  have ls : l < u := hu.lt_of_ne (by rintro rfl; linarith)
  have rs : u < r := hv.lt_of_ne (by rintro rfl; linarith)
  refine ⟨1+u,by linarith,by linarith,(id u).trans he,?_,?_⟩
  · intro x hx hu'
    rw [← show 1+(x-1)=x by ring,id]
    by_contra! k
    have t := single_cross ha p q (sub_nonneg.mpr hx) (show x-1 < u by linarith) k
    linarith
  · intro x hx
    rw [← show 1+(x-1)=x by ring,id]
    exact single_cross ha p q (hl.trans hu) (by linarith) he.ge
end
end Sun.Poly
