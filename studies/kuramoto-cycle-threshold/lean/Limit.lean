import Relaxation
open Filter Topology

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock
variable {n k : ℕ} {s r w : ℝ} {x : Fin n → ℝ}

def Uniform (s d R : ℝ) :=
  0 ≤ R ∧ R ≤ s ∧ ∀ r, 0 ≤ r → ((∀ n : ℕ, 3 ≤ n → Robust n s r (n*d)) ↔ r ≤ R)

theorem uniform_exists (hs : 0 ≤ s) (hs' : s ≤ 1) {d : ℝ} (hd : |d| ≤ arcsin s) :
    ∃ R, Uniform s d R := by
  let K := Set.Icc 0 s ∩ ⋂ n : ℕ, ⋂ _ : 3 ≤ n,
    {x : ℝ | |(n : ℝ)*d| ≤ margin n s x}
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_iInter fun n =>
    isClosed_iInter fun _ => isClosed_le continuous_const (margin_continuous n s))
  have h0 : 0 ∈ K := by
    refine ⟨⟨le_rfl,hs⟩, Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun _ => ?_⟩
    change |(n : ℝ)*d| ≤ _
    rw [zero_load, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
  obtain ⟨R,hR,hmax⟩ := hk.exists_isMaxOn ⟨0,h0⟩ continuous_id.continuousOn
  refine ⟨R,hR.1.1,hR.1.2, fun r hr => ⟨fun h => ?_,fun h n hn => ?_⟩⟩
  · have hc := robust_cap (n := 3) le_rfl hs hs' hr (h _ le_rfl)
    apply hmax (a := r)
    refine ⟨⟨hr,hc⟩,Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_⟩
    exact margin_test.mpr ((robust_iff hn hs' hr hc).mp (h n hn))
  · have ht : |(n : ℝ)*d| ≤ margin n s R := Set.mem_iInter.mp (Set.mem_iInter.mp hR.2 n) hn
    rw [robust_iff hn hs' hr (h.trans hR.1.2), ← margin_test]
    linarith only [ht,margin_gain hn hs' hr h hR.1.2,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr h)]

theorem finite_error (hn : 3 ≤ n) (hs : s ≤ 1) {R L d : ℝ}
    (hL : Uniform s d L) (hR : Threshold n s (n*d) R) :
    L ≤ R ∧ R ≤ L + π/n := by
  have hp : 0 < (n : ℝ) := by linarith [size_real hn]
  have hm := (hL.2.2 L hL.1).mpr le_rfl n hn
  refine ⟨(threshold_rule hn hs hR hL.1).mp hm,?_⟩
  by_contra! h
  let r := R - π/n
  have hr : 0 ≤ r := by unfold r; linarith [hL.1]
  have hle : r ≤ R := sub_le_self _ (by positivity)
  have hc := hle.trans hR.2.1
  have hgain := margin_gain hn hs hr hle hR.2.1
  rw [hR.2.2, abs_mul, abs_of_pos hp, show R-r = π/n by unfold r; ring,
    mul_div_cancel₀ _ hp.ne'] at hgain
  have huv : ∀ p ∈ interval, |d| ≤ mix s r p := by
    intro p hp'
    obtain ⟨k,hk,hv⟩ := floor_test hn hr hp' s
    have ht := margin_test.mp (le_refl (margin n s r)) k hk
    apply le_of_mul_le_mul_left _ hp
    linarith only [hgain,hv,ht,angle_budget s r]
  have hz := (hL.2.2 r hr).mp ((all_sizes_test hs hr hc).mpr huv)
  unfold r at hz
  linarith

theorem threshold_limit (hs : s ≤ 1) {L d : ℝ} (hL : Uniform s d L)
    (f : ℕ → ℝ) (hf : ∀ n, 3 ≤ n → Threshold n s (n*d) (f n)) :
    Tendsto f atTop (𝓝 L) := by
  have ht := (tendsto_const_nhds (x := π)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := (tendsto_const_nhds (x := L)).add ht
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact (eventually_ge_atTop 3).mono fun n hn => (finite_error hn hs hL (hf n hn)).1
  · exact (eventually_ge_atTop 3).mono fun n hn => (finite_error hn hs hL (hf n hn)).2

end PhaseLock
