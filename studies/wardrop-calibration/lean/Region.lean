import Calibration

/-!
# Convex acceptance regions

The supporting multiplier is allowed to change with the calibration.
Linear interpolation of multipliers would not give a linear effective
price. The harmonic mean interpolates in the right coordinates.
-/
open Set
noncomputable section
namespace Wardrop
variable {I : Type*} {d : I → ℕ} {θ : I → ℝ} {β p : ℝ}
variable {η : I → ℝ} {t u : ℝ}

def blend (t : ℝ) (θ η : I → ℝ) (i : I) := (1-t)*θ i + t*η i

def harmonic (t p u : ℝ) := p*u / ((1-t)*u+t*p)

theorem harmonic_bounds (hp : 0 < p) (hp' : p ≤ 1) (hu : 0 < u) (hu' : u ≤ 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    0 < (1-t)*u + t*p ∧ 0 < harmonic t p u ∧ harmonic t p u ≤ 1 := by
  have he : p*u ≤ (1-t)*u+t*p := by
    linarith only [mul_le_mul_of_nonneg_left hp' (mul_nonneg (sub_nonneg.mpr ht.2) hu.le),
      mul_le_mul_of_nonneg_left hu' (mul_nonneg ht.1 hp.le)]
  have hd := (mul_pos hp hu).trans_le he
  exact ⟨hd,div_pos (mul_pos hp hu) hd,(div_le_one hd).mpr he⟩

theorem blend_support (hc : Catalog d θ) (he : Catalog d η)
    (hs : Supports d θ p β) (hs' : Supports d η u β) (ht : t ∈ Icc (0:ℝ) 1) :
    Supports d (blend t θ η) (harmonic t p u) β := by
  obtain ⟨hD,hp,hp'⟩ := harmonic_bounds hs.1 hs.2.1 hs'.1 hs'.2.1 ht
  refine ⟨hp,hp',?_⟩
  intro i
  let z := touch (d i) (harmonic t p u * blend t θ η i)
  have hz : 0 ≤ z := touch_nonneg _ (mul_nonneg hp.le
    (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hc.1 i).le)
      (mul_nonneg ht.1 (he.1 i).le)))
  have h₁ := mul_le_mul_of_nonneg_left (support_line hc hs i hz)
    (mul_nonneg (sub_nonneg.mpr ht.2) hs'.1.le)
  have h₂ := mul_le_mul_of_nonneg_left (support_line he hs' i hz) (mul_nonneg ht.1 hs.1.le)
  change β ≤ line (d i) (harmonic t p u * blend t θ η i) z
  apply (mul_le_mul_iff_right₀ hD).mp
  have hh : ((1-t)*u+t*p)*harmonic t p u = p*u := mul_div_cancel₀ _ hD.ne'
  unfold line blend at *
  linarith only [h₁,h₂,congrArg (fun x => x*((1-t)*θ i + t*η i)*(1-z)) hh]

theorem blend_safe [Fintype I] (hc : Catalog d θ) (he : Catalog d η)
    (ht : t ∈ Icc (0:ℝ) 1) (hb : Catalog d (blend t θ η))
    (hs : Safe d θ β) (hs' : Safe d η β) : Safe d (blend t θ η) β := by
  obtain ⟨p,hp⟩ := (safe_iff hc).mp hs
  obtain ⟨u,hu⟩ := (safe_iff he).mp hs'
  exact support_safe hb (blend_support hc he hp hu ht)

theorem robust_interval {k : ℕ} (hd : 0 < k) {h l r x y : ℝ} (hb : Band h l r)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : Robust k h l r x β) (hy : Robust k h l r y β) :
    Robust k h l r ((1-t)*x+t*y) β := by
  have hz := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.1) (mul_nonneg ht.1 hy.1)
  refine ⟨hz,?_⟩
  have he : multipliers h l r ((1-t)*x+t*y) =
      blend t (multipliers h l r x) (multipliers h l r y) := by
    funext i
    rcases i with ⟨(_|_),(_|_)⟩ <;> simp [multipliers,blend] <;> ring
  have hc := band_catalog hd hb hz
  rw [he] at hc ⊢
  apply blend_safe (β := β) (band_catalog hd hb hx.1) (band_catalog hd hb hy.1) ht hc
  · exact hx.2
  exact hy.2

end Wardrop
