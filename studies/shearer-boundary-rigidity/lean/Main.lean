import Attainment
import Rates
import Sharp
import Simplicity

/-!
# Extremal separation at the smallest independence root

At every order from 32 on, all three optimization problems have minimizers.
The nearest root in the plane and the nearest other positive real root
have matching two-term logarithmic estimates. For the annular problem
the two leading constants in the bounds differ by a factor of two.
-/

open Real
noncomputable section
namespace Shearer

theorem plane_to_modulus {n : ℕ} {d : ℝ} (hd : PlaneGap n d) :
    ∃ m, ModulusGap n m ∧ m ≤ d := by
  obtain ⟨W,inst,G,a,z,hn,hc,ha,hne,hz,rfl⟩ := hd
  refine ⟨‖z‖ - a, ⟨W,inst,G,a,z,hn,hc,ha,hne,hz,rfl⟩, ?_⟩
  simpa only [Complex.norm_of_nonneg ha.1.le] using norm_sub_norm_le z (a : ℂ)

theorem plane_estimate {n : ℕ} {d : ℝ} (hn : 32 ≤ n) (hd : PlaneGap n d) :
    -(2 * log d) ≤ centre n + 12*n := by
  obtain ⟨W,inst,G,a,z,rfl,hc,ha,hne,hz,rfl⟩ := hd
  exact plane_rate hc ha hz hne hn

theorem modulus_estimate {n : ℕ} {m : ℝ} (hn : 32 ≤ n) (hm : ModulusGap n m) :
    0 < m ∧ -log m ≤ centre n + 12*n := by
  obtain ⟨W,inst,G,a,z,rfl,hc,ha,hne,hz,rfl⟩ := hm
  exact ⟨sub_pos.mpr (ha.2.2 z hz hne), modulus_rate hc ha hz hne hn⟩

/-- The extrema are taken separately. No common minimizing graph is assumed. -/
theorem extremal_gaps {n : ℕ} (hn : 32 ≤ n) :
    ∃ r d m : ℝ, IsLeast {x | RealGap n x} r ∧ IsLeast {x | PlaneGap n x} d ∧
      IsLeast {x | ModulusGap n x} m ∧
      0 < m ∧ m ≤ d ∧ d ≤ r ∧
      |2 * log r + centre n| ≤ 12*n ∧
      |2 * log d + centre n| ≤ 12*n ∧
      (centre n - 12*n)/2 ≤ -log m ∧ -log m ≤ centre n + 12*n := by
  obtain ⟨r,hr,hR⟩ := gap_min hn
  obtain ⟨d,hd,hD⟩ := plane_min hn
  obtain ⟨m,hm,hM⟩ := modulus_min hn
  have hdr := hD r (real_plane hr)
  obtain ⟨m',hm',hm'd⟩ := plane_to_modulus hd
  have hmd := (hM m' hm').trans hm'd
  obtain ⟨hm0,hmU⟩ := modulus_estimate hn hm
  have hLd := plane_estimate hn hd
  obtain ⟨g,hg,hgU⟩ := real_rate_upper hn
  have hd0 := hm0.trans_le hmd
  have h₁ := log_le_log hm0 hmd
  have h₂ := log_le_log hd0 hdr
  have h₃ := log_le_log (gap_pos hr) (hR g hg)
  refine ⟨r,d,m,⟨hr,fun _ h => hR _ h⟩,⟨hd,fun _ h => hD _ h⟩,⟨hm,fun _ h => hM _ h⟩,
    hm0,hmd,hdr,abs_le.mpr ?_,abs_le.mpr ?_,?_,hmU⟩
  · constructor <;> linarith
  · constructor <;> linarith
  · linarith

end Shearer
