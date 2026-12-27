import Deviation

/-! Long-run dispersion and the discrete-clock correction. -/
open Finset Real
noncomputable section
namespace RingFlow
variable {ι : Type} [Fintype ι] [Nonempty ι]

open Filter Topology
variable {P : Profile ι} {B : Rates ι} (C : Clock P B) {e : ι → ℝ}

theorem long_run (h : Cycle P) (he : ∑ i, e i = 1) :
    Tendsto (fun n : ℕ => variance C e n / n) atTop (𝓝 (rate C)) := by
  obtain ⟨R,_,hr⟩ := deviation C h he
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (rate C+R)/√(n:ℝ)+R/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero,Function.comp_apply] using
      ((tendsto_const_nhds (x := rate C+R)).div_atTop (tendsto_sqrt_atTop.comp hn)).add
        ((tendsto_const_nhds (x := R)).div_atTop hn)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hs := sqrt_pos_of_pos hp
  rw [Real.norm_eq_abs,div_sub' hp.ne',abs_div,abs_of_pos hp]
  apply le_trans (div_le_div_of_nonneg_right (hr n _ hs) hp.le)
  apply le_of_eq
  field_simp
  linear_combination R * sq_sqrt hp.le

def measured (C : Clock P B) (e : ι → ℝ) (n : ℕ) :=
  variance C e n / n / C.t + C.t

theorem dispersion (h : Cycle P) (he : ∑ i, e i = 1) :
    Tendsto (measured C e) atTop (𝓝 (noise P B)) := by
  have hx := ((long_run C h he).div_const C.t).add_const C.t
  rw [show rate C / C.t + C.t = noise P B by
    have ht := C.pos
    unfold rate
    field_simp
    ring] at hx
  exact hx

end RingFlow
