import Policy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J]

variable {A B : Tech J} {c : J → ℝ} {d : ℝ} {S T : Finset ℝ}

def Cyclic (A : Tech J) (c : J → ℝ) : Prop :=
  ∀ W : Submodule ℝ (J → ℝ), c ∈ W → (∀ x ∈ W, A x ∈ W) → W = ⊤

def probe (A : Tech J) (c : J → ℝ) (d : ℝ) : J → ℝ :=
  if h : ∃ v, Resolves A c d v then h.choose else 0

def frame (A : Tech J) (c : J → ℝ) (S : Finset ℝ) :=
  Submodule.span ℝ (probe A c '' (S : Set ℝ))

def Valid (S : Finset ℝ) : Prop := ∀ d ∈ S, Patient d

omit [Fintype J] in
theorem probe_mem (hd : d ∈ S) : probe A c d ∈ frame A c S :=
  Submodule.subset_span ⟨d,hd,rfl⟩

omit [Fintype J] in
theorem frame_le {W : Submodule ℝ (J → ℝ)} :
    frame A c S ≤ W ↔ ∀ d ∈ S, probe A c d ∈ W := by
  refine ⟨fun h _ hd => h (probe_mem hd), ?_⟩
  intro h
  apply Submodule.span_le.mpr
  rintro _ ⟨d,hd,rfl⟩
  exact h d hd

omit [Fintype J] in
theorem controls {A' : Tech J} (h : frame A c S = ⊤) (e : ∀ d ∈ S, A' (probe A c d) = B (probe A c d))
    : A' = B := by
  apply LinearMap.ext_on h
  rintro _ ⟨d,hd,rfl⟩
  exact e d hd

theorem frame_small (hs : S.card < Fintype.card J) : frame A c S ≠ ⊤ := by
  have e := finrank_range_le_card (R := ℝ) (fun d : S => probe A c d)
  have e' : Module.finrank ℝ (frame A c S) ≤ Fintype.card S := by
    rw [frame, Set.image_eq_range]
    exact e
  intro h
  rw [h, finrank_top, Module.finrank_pi, Fintype.card_coe] at e'
  exact hs.not_ge e'

omit [Fintype J] in
theorem separate {W : Submodule ℝ (J → ℝ)} (hc : c ∉ W) :
    ∃ f : (J → ℝ) →ₗ[ℝ] ℝ, f c = 1 ∧ ∀ v ∈ W, f v = 0 := by
  obtain ⟨f,hfc,hf⟩ := Submodule.exists_le_ker_of_notMem hc
  refine ⟨(f c)⁻¹ • f, inv_mul_cancel₀ hfc, ?_⟩
  intro v hv
  have he : f v = 0 := hf hv
  simp [he]

variable [Nonempty J]

theorem probe_resolves (hA : Interior A) (c : J → ℝ) (hd : Patient d) :
    Resolves A c d (probe A c d) := by
  rw [probe, dite_eq_left (shadow_exists hA c hd)]
  exact (shadow_exists hA c hd).choose_spec

theorem probe_formula (hA : Interior A) (c : J → ℝ) (hd : Patient d) :
    A (probe A c d) = d⁻¹ • (probe A c d - c) := by
  have e := (probe_resolves hA c hd : probe A c d = c + d • A (probe A c d))
  have h : probe A c d - c = d • A (probe A c d) := sub_eq_iff_eq_add'.mpr e
  rw [h, inv_smul_smul₀ hd.1.ne']

theorem proper_excludes (hA : Interior A) (hy : Cyclic A c)
    (hv : Valid S) (hs : frame A c S ≠ ⊤) : c ∉ frame A c S := by
  intro h
  apply hs
  apply hy _ h
  change frame A c S ≤ (frame A c S).comap A
  rw [frame_le]
  intro t ht
  change A (probe A c t) ∈ frame A c S
  rw [probe_formula hA c (hv t ht)]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (probe_mem ht) h)

end Commons
