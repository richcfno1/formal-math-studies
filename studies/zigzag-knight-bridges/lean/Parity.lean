import Identity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset
namespace Zigzag
noncomputable section

open Filter Topology

def side (z : ℝ) : Filter ℕ := atTop ⊓ principal {n | r n = z}

theorem side_event (z : ℝ) : ∀ᶠ n in side z, 5 ≤ n ∧ r n = z := by
  rw [side,eventually_inf_principal]
  exact (eventually_ge_atTop 5).mono fun _ h hr => ⟨h,hr⟩

theorem join_sides : side 0 ⊔ side 1 = atTop := by
  have h : {n | r n = 0} ∪ {n | r n = 1} = Set.univ := by
    ext n
    simp only [Set.mem_union,Set.mem_ofPred_eq,r,Set.mem_univ,iff_true]
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with hh|hh <;> simp [hh]
  rw [side,side,← inf_sup_left,sup_principal,h,principal_univ,inf_top_eq]

theorem sigma_limit (z : ℝ) : Tendsto sigma (side z) (𝓝 0) := by
  exact ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).mono_left
    inf_le_left

theorem side_first {f : Fn} (hf : Test f) (z : ℝ) :
    Tendsto (fun n => E n f) (side z) (𝓝 (f q 0 z)) := by
  obtain ⟨c,hc⟩ := E_first hf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    _ ((tendsto_const_div_atTop_nhds_zero_nat c).mono_left inf_le_left)
  refine (side_event z).mono fun n hn => ?_
  have h := hc n hn.1
  rw [hn.2,t,mul_one_div] at h
  rw [Real.norm_eq_abs]
  exact h

def limitFactor (m j : ℕ) : ℝ := (0:ℝ) ^ (m-1-j) * m.choose j

theorem factor_limit (m j : ℕ) (z : ℝ) :
    Tendsto (fun n => factor n m j) (side z) (𝓝 (limitFactor m j)) := by
  have h : Tendsto (fun n => 2*sigma n) (side z) (𝓝 0) := by
    simpa using (sigma_limit z).const_mul 2
  exact (h.pow _).mul_const _

theorem sum_limitFactor (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (m+1), limitFactor (m+1) j * f j = ((m:ℝ)+1)*f m := by
  rw [sum_range_succ,sum_eq_zero]
  · simp [limitFactor,Nat.choose_succ_self_right]
  intro j hj
  rw [mem_range] at hj
  simp [limitFactor,zero_pow (show m-j ≠ 0 by omega)]

end
end Zigzag
