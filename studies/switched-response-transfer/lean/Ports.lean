import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
/-!
Four observed blocks of a switched system. The scalar response at the
private pair of ports is hidden. No controllability assumption is used.
-/

noncomputable section
open LinearMap Submodule Module

namespace Response
variable {A P Q X : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup X] [Module ℝ X]

/-- A direct block, one shift block per mode, a column and a row. -/
structure Record (A P Q : Type)
    [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q] where
  H : P →ₗ[ℝ] Q
  G : A → P →ₗ[ℝ] Q
  r : Q
  l : P →ₗ[ℝ] ℝ

/-- The state type is an explicit parameter, independent of the port types. -/
structure Model (A P Q X : Type)
    [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
    [AddCommGroup X] [Module ℝ X] where
  J : P →ₗ[ℝ] X
  K : X →ₗ[ℝ] Q
  T : A → X →ₗ[ℝ] X
  x : X
  y : X →ₗ[ℝ] ℝ

variable (D : Record A P Q) (M : Model A P Q X)

def observe : Record A P Q where
  H := M.K ∘ₗ M.J
  G a := M.K ∘ₗ ((M.T a) ∘ₗ M.J)
  r := M.K M.x
  l := M.y ∘ₗ M.J

/-- The head of a list is the last mode applied. -/
def run : List A → X →ₗ[ℝ] X
  | [] => LinearMap.id
  | a :: w => M.T a ∘ₗ run w

def answer (w : List A) : ℝ := M.y (run M w M.x)

def nullPorts := (ker D.H ⊓ ⨅ a, ker (D.G a)) ⊓ ker D.l

def outSpace := (range D.H ⊔ ⨆ a, range (D.G a)) ⊔ ℝ ∙ D.r

def pivot := finrank ℝ (range D.H)

def portCost := finrank ℝ (P ⧸ nullPorts D) + finrank ℝ (outSpace D)

def tight : Prop := finrank ℝ X + pivot (observe M) = portCost (observe M)

def covered : Prop := ker M.K ≤ range M.J

theorem input_bound : ker M.J ≤ nullPorts (observe M) := by
  refine le_inf (le_inf (ker_le_ker_comp _ _) (le_iInf fun a => ?_)) (ker_le_ker_comp _ _)
  exact (ker_le_ker_comp M.J (M.T a)).trans (ker_le_ker_comp _ M.K)

theorem output_bound : outSpace (observe M) ≤ range M.K := by
  refine sup_le (sup_le (range_comp_le_range _ _)
    (iSup_le fun a => range_comp_le_range _ _)) ?_
  exact (span_singleton_le_iff_mem _ _).2 ⟨M.x, rfl⟩

variable [FiniteDimensional ℝ X]

theorem pivot_decomposition :
    pivot (observe M) + finrank ℝ ↥(range M.J ⊓ ker M.K) = finrank ℝ (range M.J) := by
  have h := finrank_range_add_finrank_ker (M.K ∘ₗ (range M.J).subtype)
  rw [range_comp, range_subtype, ker_comp, ← finrank_map_subtype_eq,
    map_comap_eq, range_subtype] at h
  change finrank ℝ (range (M.K ∘ₗ M.J)) + _ = _
  rw [range_comp]
  exact h

theorem covered_dimension (h : covered M) :
    finrank ℝ (range M.J) = pivot (observe M) + finrank ℝ (ker M.K) := by
  have d := pivot_decomposition M
  rw [inf_eq_right.mpr h] at d
  exact d.symm

variable [FiniteDimensional ℝ P]

theorem dimension_bound : portCost (observe M) ≤ finrank ℝ X + pivot (observe M) := by
  have h₁ := finrank_mono (input_bound M)
  have h₂ := finrank_mono (output_bound M)
  have h₃ := finrank_mono (show range M.J ⊓ ker M.K ≤ ker M.K from inf_le_right)
  have h₄ := pivot_decomposition M
  have h₅ := finrank_range_add_finrank_ker M.K
  have h₆ := finrank_range_add_finrank_ker M.J
  have h₇ := finrank_quotient_add_finrank (nullPorts (observe M))
  unfold portCost
  omega

theorem tight_iff :
    tight M ↔ ker M.J = nullPorts (observe M) ∧ range M.K = outSpace (observe M) ∧
      covered M := by
  have h₁ := finrank_mono (input_bound M)
  have h₂ := finrank_mono (output_bound M)
  have h₃ := finrank_mono (show range M.J ⊓ ker M.K ≤ ker M.K from inf_le_right)
  have h₄ := pivot_decomposition M
  have h₅ := finrank_range_add_finrank_ker M.K
  have h₆ := finrank_range_add_finrank_ker M.J
  have h₇ := finrank_quotient_add_finrank (nullPorts (observe M))
  unfold tight portCost
  constructor
  · intro h
    refine ⟨eq_of_le_of_finrank_eq (input_bound M) (by omega),
      (eq_of_le_of_finrank_eq (output_bound M) (by omega)).symm, ?_⟩
    exact inf_eq_right.mp (eq_of_le_of_finrank_eq
      (show range M.J ⊓ ker M.K ≤ ker M.K from inf_le_right) (by omega))
  · rintro ⟨hj, hk, hc⟩
    rw [← hj] at h₇
    rw [← hj, ← hk]
    have h₈ := covered_dimension M hc
    omega

theorem tight_covered (h : tight M) : covered M := ((tight_iff M).mp h).2.2

end Response
