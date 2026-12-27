import Even

/-!
# Averages of cyclic shifts

The gap vector of a smoothed schedule is a convex combination of
rotations of a more concentrated schedule. A strict response estimate
sees the entire loss of squared gap length.
-/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

def Smoother (g h : ZMod m → ℕ) : Prop :=
  ∃ c, ShiftMean c ∧ ∀ i, (g i:ℝ) = mixture c (fun j => h j) i

def Rotation (g h : ZMod m → ℕ) : Prop := ∃ j, ∀ i, g i = h (i-j)

def spread (g : ZMod m → ℕ) : ℝ := ∑ i, (g i:ℝ)^2

variable {c : ZMod m → ℝ}

theorem shift_gap (hc : ShiftMean c)
    (he : ∀ i, (g i:ℝ) = mixture c (fun i => h i) i) :
    ∑ i, ∑ j, c j * ((h (i-j):ℝ)-g i)^2 = spread h-spread g := by
  have h₀ (i : ZMod m) : ∑ j, c j * ((h (i-j):ℝ)-g i)^2 =
      mixture c (fun i => (h i:ℝ)^2) i - (g i:ℝ)^2 := by
    have h₁ (j : ZMod m) : c j * ((h (i-j):ℝ)-g i)^2 =
        c j*(h (i-j):ℝ)^2 - (2*g i:ℝ)*(c j*h (i-j)) + c j*(g i:ℝ)^2 := by ring
    simp_rw [h₁]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hc.2]
    have hv := he i
    unfold mixture at hv ⊢
    rw [← hv]
    ring
  simp_rw [h₀]
  rw [sum_sub_distrib,mixture_total hc,spread,spread]

theorem smooth_spread (hs : Smoother g h) : spread g ≤ spread h := by
  obtain ⟨c,hc,he⟩ := hs
  rw [← sub_nonneg,← shift_gap hc he]
  exact sum_nonneg fun _ _ => sum_nonneg fun j _ => mul_nonneg (hc.1 j) (sq_nonneg _)

theorem rigid_shift (hs : Smoother g h) (hz : spread g=spread h) : Rotation g h := by
  obtain ⟨c,hc,he⟩ := hs
  have hn : ∃ j, 0<c j := by
    by_contra! hh
    have h₀ := sum_nonpos (s := univ) fun j _ => hh j
    rw [hc.2] at h₀
    linarith
  obtain ⟨j,hj⟩ := hn
  have hu := shift_gap hc he
  rw [hz,sub_self] at hu
  have h₀ (i j : ZMod m) (_ : j ∈ univ) : 0 ≤ c j * ((h (i-j):ℝ)-g i)^2 :=
    mul_nonneg (hc.1 j) (sq_nonneg _)
  refine ⟨j,fun i => ?_⟩
  have h₁ := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun i _ => sum_nonneg (h₀ i))).mp hu i (mem_univ _)
  have h₂ := (sum_eq_zero_iff_of_nonneg (h₀ i)).mp h₁ j (mem_univ _)
  exact_mod_cast (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h₂).resolve_left hj.ne'))).symm

theorem smooth_lag (hr : Rate r) (hg : Timing g n) (hh : Timing h n)
    (hc : ShiftMean c) (he : ∀ i, (g i:ℝ) = mixture c (fun i => h i) i)
    (i : ZMod m) (hk : k ≤ m) :
    r ^ lag g i k ≤ mixture c (fun i => r ^ lag h i k) i :=
  mix_bound hr (lag_bound hg i hk) hc (f := fun j => lag h (i-j) k)
    (fun j => lag_bound hh (i-j) hk) (lag_mix he i k)

theorem smooth_pulse (hr : Rate r) (hg : Timing g n) (hh : Timing h n)
    (hc : ShiftMean c) (he : ∀ i, (g i:ℝ) = mixture c (fun i => h i) i)
    (i : ZMod m) : pulse r g i ≤ mixture c (pulse r h) i := by
  have h₀ := sum_le_sum (s := range m) fun _ hk =>
    smooth_lag hr hg hh hc he i (mem_range.mp hk).le
  unfold mixture at h₀
  conv_rhs at h₀ => rw [sum_comm]
  simp only [← mul_sum] at h₀
  rw [pulse_formula hg,mixture]
  simp_rw [pulse_formula hh,div_eq_mul_inv,← mul_assoc,← sum_mul]
  exact mul_le_mul_of_nonneg_right h₀ (inv_nonneg.mpr (denominator hr hg).le)

theorem window_upper (hr : Rate r) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) (hk : k≤m) : window r g k ≤ window r h k := by
  obtain ⟨c,hc,he⟩ := hs
  have h₀ := sum_le_sum (s := univ) fun i _ => smooth_lag hr hg hh hc he i hk
  rw [mixture_total hc] at h₀
  exact h₀

theorem first_window (hr : Rate r) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) :
    window r g 1 + curve r n*(spread h-spread g) ≤ window r h 1 := by
  obtain ⟨c,hc,he⟩ := hs
  have h₀ (i) : r^(g i) + curve r n * (mixture c (fun j => (h j:ℝ)^2) i - (g i:ℝ)^2) ≤
      mixture c (fun j => r^(h j)) i := by
    have le (z : ZMod m → ℕ) (hz : Timing z n) (j) : z j ≤ n := by
      simpa using lag_bound hz j (show 1≤m from NeZero.pos m)
    exact mix_support hr (le g hg i) hc (f := fun j => h (i-j)) (fun j => le h hh _) (he i)
  have h₁ := sum_le_sum (s := univ) (fun i _ => h₀ i)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,mixture_total hc,mixture_total hc] at h₁
  simpa only [window,lag_one,spread] using h₁

theorem smoothing_stability (hr : Rate r) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) :
    curve r n*(spread h-spread g) ≤ (visits r h-visits r g)*(1-r^n) := by
  by_cases hm : 1<m
  · have h₁ := mem_range.mpr hm
    have h₀ := sum_le_sum (s := (range m).erase 1) fun _ hk =>
      window_upper hr hg hh hs (mem_range.mp (mem_erase.mp hk).2).le
    rw [sum_erase_eq_sub h₁,sum_erase_eq_sub h₁,← visit_formula hr hg,← visit_formula hr hh] at h₀
    linarith [first_window hr hg hh hs]
  · have hm' : m=1 := by have := NeZero.pos m;omega
    have he : g=h := by
      funext i
      have ha := lag_period hg i
      have hb := lag_period hh i
      have ha' : lag g i 1=n := by simpa only [← hm'] using ha
      have hb' : lag h i 1=n := by simpa only [← hm'] using hb
      simpa using ha'.trans hb'.symm
    rw [he,sub_self,sub_self,zero_mul,mul_zero]

end
end Season
