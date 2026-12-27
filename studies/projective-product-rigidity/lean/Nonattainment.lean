import Tuning
import Examples

/-! # A strict gap between a supremum and every positive choice -/
namespace Projective

noncomputable def exampleLayer : Layer (Fin 3) (Fin 3) :=
  ⟨exampleMatrix,1/2,by norm_num [Interior],example_cap⟩

noncomputable def exampleChain : Cascade (Fin 3) (Fin 3) :=
  .next exampleLayer (.next exampleLayer (.last exampleLayer))

theorem example_value : pathValue exampleChain = 1/8 := by
  let r : Fin 2 → Fin 3 := ![0,1]
  have he : weight exampleLayer.data r r = 1/2 := by
    apply (tau_eq (slice_cap example_cap r r)).mpr
    refine ⟨0,1,0,1,?_⟩
    change gap exampleMatrix (1/2) 0 1 0 1 = 0
    norm_num [gap,exampleMatrix]
  apply le_antisymm
  · exact (path_le_budget exampleChain).trans (by norm_num [exampleChain,budget,exampleLayer])
  have h₁ : (1:ℝ)/2 * (1/2) ≤ optimum r (.next exampleLayer (.last exampleLayer)) r := by
    rw [optimum]
    apply le_trans _ (le_peak _ r)
    simp [optimum,he]
  have h₂ : (1:ℝ)/8 ≤ optimum r exampleChain r := by
    rw [exampleChain,optimum]
    apply le_trans _ (le_peak _ r)
    rw [he]
    linarith
  exact h₂.trans <| (le_peak (fun t => optimum t exampleChain r) r).trans
    (le_peak (fun s => peak (fun t => optimum t exampleChain s)) r)

theorem positive_strict (M : Matrix (Fin 3) (Fin 3) ℝ) (h : full exampleChain M) :
    tau M < 1/8 := by
  apply lt_of_le_of_ne ((path_bound (full_gated h)).trans example_value.le)
  intro he
  have ht := (tuning_test exampleLayer (.next exampleLayer (.last exampleLayer))).mp
    ⟨M,h,by norm_num [he,budget,exampleLayer]⟩
  rw [tunable] at ht
  have hr : exampleMatrix.rank ≤ 2 := ht.2.1
  rw [example_rank] at hr
  omega

theorem unattained :
    IsLUB {a | ∃ M, full exampleChain M ∧ tau M = a} (1/8) ∧
    (∀ M, full exampleChain M → tau M < 1/8) ∧
    ∃ M, thin exampleChain M ∧ tau M = 1/8 := by
  obtain ⟨M,h,e⟩ := (path_optimum exampleChain).2
  exact ⟨example_value ▸ positive_supremum exampleChain,positive_strict,M,h,e.trans example_value⟩

end Projective
