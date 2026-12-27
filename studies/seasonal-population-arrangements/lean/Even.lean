import Discount

/-!
# Balanced spacings at every density

The sum of the post-pulse states is an affine surrogate for reciprocal
second moment. It has an exact minimum at schedules with balanced windows.
-/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

def visits (r : ℝ) (g : ZMod m → ℕ) : ℝ := ∑ i, pulse r g i
def window (r : ℝ) (g : ZMod m → ℕ) (k : ℕ) : ℝ := ∑ i, r ^ lag g i k

def uneven (g : ZMod m → ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ range m, ∑ i, excess (lag g i k) (k*n/m)

theorem visit_formula (hr : Rate r) (hg : Timing g n) :
    visits r g * (1-r^n) = ∑ k ∈ range m, window r g k := by
  unfold visits
  rw [sum_mul]
  simp_rw [pulse_formula hg,div_mul_cancel₀ _ (denominator hr hg).ne',history,window]
  exact sum_comm

theorem uneven_nonneg (g : ZMod m → ℕ) (n : ℕ) : 0 ≤ uneven g n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => excess_nonneg _ _

theorem uneven_zero (g : ZMod m → ℕ) (n : ℕ) :
    uneven g n = 0 ↔ Evenly g n := by
  have hz (k) (i : ZMod m) (_ : i ∈ univ) : 0 ≤ excess (lag g i k) (k*n/m) :=
    excess_nonneg _ _
  constructor
  · intro he i k hk
    have ht := (sum_eq_zero_iff_of_nonneg (s := range m) (fun j _ => sum_nonneg (hz j))).mp
      he k (mem_range.mpr hk)
    exact (excess_zero ..).mp ((sum_eq_zero_iff_of_nonneg (hz k)).mp ht i (mem_univ i))
  · intro h
    exact sum_eq_zero fun k hk => sum_eq_zero fun i _ =>
      (excess_zero ..).mpr (h i k (mem_range.mp hk))

def affine (m n k : ℕ) (r : ℝ) : ℝ :=
  m*r^(k*n/m) + slope r (k*n/m)*((k*n:ℕ)-m*(↑(k*n/m:ℕ):ℝ))

theorem affine_sum (hg : Timing g n) (k : ℕ) (r : ℝ) :
    ∑ i, (r^(k*n/m)+slope r (k*n/m)*((lag g i k:ℝ)-↑(k*n/m:ℕ))) = affine m n k r := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,
    sum_const,nsmul_eq_mul,card_univ,ZMod.card,← Nat.cast_sum,lag_total hg,affine]

theorem floor_bound (hk : k ≤ m) (n : ℕ) : k*n/m ≤ n := by
  have h := Nat.div_le_div_right (c := m) (Nat.mul_le_mul_right n hk)
  rwa [Nat.mul_div_cancel_left _ (NeZero.pos m)] at h

theorem balanced_window (hh : Timing h n) (he : Evenly h n) (hk : k<m) (r : ℝ) :
    window r h k = affine m n k r := by
  rw [← affine_sum hh]
  refine sum_congr rfl fun i _ => ?_
  rcases he i k hk with hi|hi
  · simp [hi]
  · rw [hi,Nat.cast_add,Nat.cast_one,slope]
    ring

theorem window_lower (hr : Rate r) (hg : Timing g n) (hh : Timing h n)
    (he : Evenly h n) (hk : k<m) :
    window r h k + curve r n * (∑ i, excess (lag g i k) (k*n/m)) ≤ window r g k := by
  have hu := sum_le_sum (s := univ) fun i _ =>
    power_support hr (floor_bound hk.le n) (lag_bound hg i hk.le)
  rw [sum_add_distrib,← mul_sum,affine_sum hg] at hu
  rw [balanced_window hh he hk]
  exact hu

theorem even_stability (hr : Rate r) (hg : Timing g n) (hh : Timing h n)
    (he : Evenly h n) :
    curve r n * uneven g n ≤ (visits r g-visits r h)*(1-r^n) := by
  have hu := sum_le_sum (s := range m) fun _ hk => window_lower hr hg hh he (mem_range.mp hk)
  rw [sum_add_distrib,← mul_sum,← visit_formula hr hh,← visit_formula hr hg] at hu
  unfold uneven
  linarith

theorem even_bound (hr : Rate r) (hg : Timing g n) (hh : Timing h n)
    (he : Evenly h n) : visits r h ≤ visits r g := by
  have h₁ := mul_nonneg (curve_pos hr n).le (uneven_nonneg g n)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (h₁.trans (even_stability hr hg hh he))
    (denominator hr hg))

theorem even_iff (hr : Rate r) (hg : Timing g n) (hh : Timing h n)
    (he : Evenly h n) : visits r g = visits r h ↔ Evenly g n := by
  constructor
  · intro hz
    have ht := even_stability hr hg hh he
    rw [hz,sub_self,zero_mul] at ht
    exact (uneven_zero ..).mp (le_antisymm
      (nonpos_of_mul_nonpos_right ht (curve_pos hr n)) (uneven_nonneg _ _))
  · intro he'
    exact le_antisymm (even_bound hr hh hg he') (even_bound hr hg hh he)

end
end Season
