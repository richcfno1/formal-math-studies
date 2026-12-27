import Uniform
import Limit

/-! Sharp, attainable bounds on the long-run winding precision of actual walks. -/
open Finset Real
noncomputable section
namespace RingFlow
variable {ι : Type} [Fintype ι] [Nonempty ι]

open Filter Topology

variable {P : Profile ι} {B : Rates ι} {e : ι → ℝ}

def Observes (P : Profile ι) (B : Rates ι) (e : ι → ℝ) (x : ℝ) :=
  ∃ C : Clock P B, Tendsto (measured C e) atTop (𝓝 x)

theorem identifies (h : Cycle P) (he : ∑ i, e i = 1) (x : ℝ) :
    Observes P B e x ↔ noise P B = x := by
  constructor
  · rintro ⟨C,ht⟩
    exact tendsto_nhds_unique (dispersion C h he) ht
  rintro rfl
  obtain ⟨C⟩ := clock_exists P B
  exact ⟨C,dispersion C h he⟩

theorem inverse_precision (h : Cycle P) (he : ∑ i, e i = 1)
    {A : ℝ} (ha : 0 < A) :
    ∃ k : ℝ, ∃ hk : 0 < k, demand P k = A ∧
      affinity (design P hk) = A ∧ Observes P (design P hk) e (frontier P k) ∧
      ∀ D : Rates ι, ∀ x : ℝ, Observes P D e x → affinity D ≤ A →
        frontier P k + defect P D k ≤ x ∧
        (x = frontier P k ↔ D = design P hk) := by
  obtain ⟨k,⟨hk,hk'⟩,_⟩ := calibrate P ha
  refine ⟨k,hk,hk',(design_affinity P hk).trans hk',
    (identifies h he _).mpr (design_noise P hk),?_⟩
  intro D x hx hd
  rw [← (identifies h he x).mp hx]
  have hl := hd.trans_eq hk'.symm
  refine ⟨primal_gap P D hk hl,fun eq => (pareto P D hk).mp ⟨hl,eq.le⟩,?_⟩
  rintro rfl
  exact design_noise P hk

theorem edge_winding [DecidableEq ι] (h : Cycle P) (C : Clock P B) (a : ι) :
    let seam := fun i => if P.s i = P.s a then (1:ℝ) else 0
    Tendsto (measured C seam) atTop (𝓝 (noise P B)) := by
  apply dispersion C h
  simp
end RingFlow
