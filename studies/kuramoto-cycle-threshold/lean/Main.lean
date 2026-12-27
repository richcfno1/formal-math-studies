import RingModel

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock
variable {n k : ℕ} {s r w : ℝ} {x : Fin n → ℝ}

theorem threshold_unique_exists (hn : 3 ≤ n) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hw : |w| ≤ n * arcsin s) : ∃! R, Threshold n s w R := by
  obtain ⟨R,hR⟩ := threshold_exists hn hs hw
  exact ⟨R,hR,fun _ h => threshold_unique hn hs' h hR⟩

theorem exact_guarantee (hn : 3 ≤ n) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ R, Threshold n s 0 R ∧ ∀ r, 0 ≤ r → (Guaranteed n s r ↔ r ≤ R) := by
  have ha := arcsin_nonneg.mpr hs
  obtain ⟨R,hR⟩ := threshold_exists (w := 0) hn hs (by rw [abs_zero]; positivity)
  exact ⟨R,hR,fun _ hr => guarantee_equiv.trans (threshold_rule hn hs' hR hr)⟩

theorem all_rings (hs : s ≤ 1) (hr : 0 ≤ r) (hrs : r ≤ s) :
    (∀ n : ℕ, 3 ≤ n → Guaranteed n s r) ↔
    sin (peak s r * arcsin (2*r-s)) ≤ s-r+r*peak s r := by
  simp only [guarantee_equiv]
  exact universal_test hs hr hrs

theorem cardinal_reversal : ¬ Guaranteed 5 (1/2) sample ∧ Guaranteed 6 (1/2) sample := by
  simpa only [guarantee_equiv] using five_six

theorem threshold_reversal {R Q : ℝ} (h : Threshold 5 (1/2) 0 R)
    (g : Threshold 6 (1/2) 0 Q) : R < sample ∧ sample ≤ Q := by
  have hp : 0 ≤ sample := by norm_num [sample]
  exact ⟨lt_of_not_ge (five_six.1 ∘ (threshold_rule (by decide) (by norm_num) h hp).mpr),
    (threshold_rule (by decide) (by norm_num) g hp).mp five_six.2⟩

theorem optimal_order (hs : 0 < s) (hs' : s < 1) {L : ℝ} (hL : Uniform s 0 L) :
    ∃ c > 0, ∀ n : ℕ, 3 ≤ n → ∀ R, Threshold n s 0 R →
      c ≤ (n : ℝ)*(R-L) ∧ (n : ℝ)*(R-L) ≤ π := by
  have hne : L < s := by
    apply lt_of_le_of_ne hL.2.1
    rintro rfl
    have h5 := (hL.2.2 L hs.le).mpr le_rfl 5 (by decide)
    rw [mul_zero] at h5
    exact (by decide : ¬ (5:ℕ) ≤ 4) ((cap_iff (by decide) hs hs'.le).mp h5)
  refine ⟨cos (arcsin s) * (arcsin s - arcsin (2*L-s)),mul_pos ?_ ?_,?_⟩
  · apply cos_pos_of_mem_Ioo
    exact ⟨by linarith [arcsin_nonneg.mpr hs.le,pi_pos],arcsin_lt_pi_div_two.mpr hs'⟩
  · have := hL.1
    have := arc_gain (x := 2*L-s) (by linarith) hs'.le (by linarith)
    linarith
  · intro m hm R hR
    refine ⟨finite_lower hm hs hs'.le hR hL,?_⟩
    have he := (finite_error hm hs'.le hL (R := R) (by simpa using hR)).2
    have hp : 0 < (m : ℝ) := by linarith [size_real hm]
    rw [mul_comm,← le_div_iff₀ hp]
    linarith

end PhaseLock
