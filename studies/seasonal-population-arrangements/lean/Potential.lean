import Mix

/-! A family of pulse potentials. The difference of two translated
reciprocal functions admits a positive quadratic remainder and a
uniform slope bound on all post-pulse states. -/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

def gain (A t z : ℝ) : ℝ := stock A (t*z) - stock A (t*(z-1))

def gradient (A t z : ℝ) : ℝ := t * ((stock A (t*z))^2 - (stock A (t*(z-1)))^2)

def factor (A t : ℝ) : ℝ := t^2 * (1/A)^3

variable {x y : ℝ}

theorem reciprocal_identity (hx : t*x<A) (hy : t*y<A) :
    stock A (t*y) - stock A (t*x) - t*(stock A (t*x))^2*(y-x) =
      t^2*(y-x)^2 * (stock A (t*y)*(stock A (t*x))^2) := by
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr hy
  unfold stock
  field_simp
  ring

theorem below (hx : t*x<A) (ht : 0≤t) : t*(x-1)<A := by linarith

theorem stock_difference (hx : t*x<A) (ht : 0≤t) :
    gain A t x = t*stock A (t*x)*stock A (t*(x-1)) := by
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr (below hx ht)
  unfold gain stock
  field_simp
  ring

theorem increasing_stock (hx : t*x<A) (ht : 0≤t) :
    stock A (t*(x-1)) ≤ stock A (t*x) := by
  rw [← sub_nonneg]
  change 0 ≤ gain A t x
  rw [stock_difference hx ht]
  exact mul_nonneg (mul_nonneg ht (stock_pos hx).le) (stock_pos (below hx ht)).le

theorem gain_tangent (hx : t*x<A) (hy : t*y<A) (ht : 0≤t) :
    gain A t x + gradient A t x*(y-x) ≤ gain A t y := by
  have h₁ := reciprocal_identity hx hy
  have h₂ := reciprocal_identity (below hx ht) (below hy ht)
  have h₃ := mul_self_le_mul_self (stock_pos (below hx ht)).le (increasing_stock hx ht)
  have h₄ := mul_le_mul (increasing_stock hy ht) h₃
    (mul_nonneg (stock_pos (below hx ht)).le (stock_pos (below hx ht)).le) (stock_pos hy).le
  have h₅ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg (sq_nonneg t) (sq_nonneg (y-x)))
  unfold gain gradient
  linarith only [h₁,h₂,h₅]

theorem gradient_lower (ha : 0<A) (hx : t*x<A) (ht : 0≤t) (h₀ : 1≤x) :
    2*factor A t ≤ gradient A t x := by
  have hp := one_div_pos.mpr ha
  have hn : 1/A ≤ stock A (t*(x-1)) :=
    one_div_le_one_div_of_le (sub_pos.mpr (below hx ht)) (sub_le_self _
      (mul_nonneg ht (sub_nonneg.mpr h₀)))
  have hu := hn.trans (increasing_stock hx ht)
  have he := mul_le_mul hu hn hp.le (stock_pos hx).le
  have hb : t*(1/A)^2 ≤ gain A t x := by
    rw [stock_difference hx ht,mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left he ht
  have hs : 2*(1/A) ≤ stock A (t*x)+stock A (t*(x-1)) := by linarith
  have hg : 0 ≤ gain A t x := (mul_nonneg ht (sq_nonneg _)).trans hb
  have hh := mul_le_mul hb hs (by linarith) hg
  have hhh := mul_le_mul_of_nonneg_left hh ht
  unfold gradient factor
  unfold gain at hhh
  linarith only [hhh]

theorem pulse_input (ha : Level r A) (hg : Timing g n) (i : ZMod m)
    (_ht : 0 ≤ t) (hu : t ≤ 1) :
    t*pulse r g i < A := by
  have hr := pulse_bounds ha.1 hg i
  exact (mul_le_of_le_one_left (pulse_positive ha.1 hg i) hu).trans_lt (hr.2.trans_lt ha.2)

theorem energy_support {c : ZMod m → ℝ} (ha : Level r A) (hg : Timing g n) (hh : Timing h n)
    (hc : ShiftMean c) (he : ∀ i, (g i:ℝ) = mixture c (fun i => h i) i)
    (ht : 0≤t) (hu : t ≤ 1) (i : ZMod m) :
    gain A t (pulse r g i) + 2*factor A t*(mixture c (pulse r h) i-pulse r g i) ≤
      mixture c (fun j => gain A t (pulse r h j)) i := by
  let x := pulse r g i
  have h₀ := pulse_input ha hg i ht hu
  have h₁ := smooth_pulse ha.1 hg hh hc he i
  have h₂ := gradient_lower (base_pos ha) h₀ ht (pulse_bounds ha.1 hg i).1
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h₁)
  have h₄ (j) :
      c j*(gain A t x - gradient A t x*x) + gradient A t x*(c j*pulse r h (i-j)) ≤
        c j*gain A t (pulse r h (i-j)) := by
    have hz := gain_tangent h₀ (pulse_input ha hh (i-j) ht hu) ht
    unfold x
    linarith only [mul_le_mul_of_nonneg_left hz (hc.1 j)]
  have h₅ := sum_le_sum (s := univ) fun j _ => h₄ j
  rw [sum_add_distrib,← sum_mul,hc.2,← mul_sum] at h₅
  unfold x at h₅
  unfold mixture at h₃ ⊢
  linarith only [h₃,h₅]

def income (r A t : ℝ) (g : ZMod m → ℕ) : ℝ := ∑ i, gain A t (pulse r g i)

theorem income_bound (ha : Level r A) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) (ht : 0≤t) (hu : t≤1) :
    2*factor A t * (visits r h-visits r g) ≤ income r A t h-income r A t g := by
  obtain ⟨c,hc,he⟩ := hs
  have hp := sum_le_sum (s := univ) fun i _ => energy_support ha hg hh hc he ht hu i
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,mixture_total hc,mixture_total hc] at hp
  unfold income visits
  linarith

end
end Season
