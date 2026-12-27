import Probes

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

omit [Fintype J] [Nonempty J] in
theorem positive_ne (hc : Positive c) (j : J) : c ≠ 0 :=
  fun he => (hc j).ne' (congrFun he j)

theorem probe_ne (hA : Interior A) (hc : Positive c) (hd : Patient d) :
    A (probe A c d) ≠ 0 :=
  positive_ne (acts_positive hA (shadow_positive hA hc hd (probe_resolves hA c hd)))
    (Classical.arbitrary J)

/-- Projection parallel to c using a normalized functional. -/
def dropAlong (c : J → ℝ) (f : (J → ℝ) →ₗ[ℝ] ℝ) : Tech J :=
  LinearMap.id - f.smulRight c

omit [Fintype J] [Nonempty J] in
theorem drop_apply (f : (J → ℝ) →ₗ[ℝ] ℝ) (v : J → ℝ) :
    dropAlong c f v = v - f v • c := rfl

theorem projected_action (hA : Interior A) (hd : Patient d)
    {f : (J → ℝ) →ₗ[ℝ] ℝ} (hf : f c = 1) (hz : f (probe A c d) = 0) :
    dropAlong c f (A (probe A c d)) = d⁻¹ • probe A c d := by
  rw [probe_formula hA c hd, map_smul, map_sub, drop_apply, drop_apply, hz, hf]
  simp

theorem proper_independent (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hn : frame A c S ≠ ⊤) :
    LinearIndependent ℝ (fun d : S => probe A c d.val) := by
  obtain ⟨f,hf,hz⟩ := separate (proper_excludes hA hy hv hn)
  let P : Module.End ℝ (J → ℝ) := (dropAlong c f).comp A
  have hi : Function.Injective (fun d : S => (d.val)⁻¹) :=
    fun _ _ h => Subtype.ext (inv_injective h)
  have he (d : S) : P.HasEigenvector d.val⁻¹ (probe A c d.val) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · exact projected_action hA (hv _ d.property) hf (hz _ (probe_mem d.property))
    · exact positive_ne (shadow_positive hA hc (hv _ d.property)
        (probe_resolves hA c (hv _ d.property))) (Classical.arbitrary J)
  exact P.eigenvectors_linearIndependent' _ hi _ he

/-- A proper span would produce n distinct eigenlines inside itself. -/
theorem full_frame (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hs : S.card = Fintype.card J) : frame A c S = ⊤ := by
  by_contra hn
  have hi' := proper_independent hA hc hy hv hn
  apply hn
  rw [frame, Set.image_eq_range]
  apply hi'.span_eq_top_of_card_eq_finrank'
  rw [Module.finrank_pi, Fintype.card_coe, hs]

theorem enough_probes (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hs : Fintype.card J ≤ S.card) : frame A c S = ⊤ := by
  obtain ⟨T,_,ht,hc'⟩ := exists_subsuperset_card_eq (empty_subset S)
    (by simp : (∅ : Finset ℝ).card ≤ Fintype.card J) hs
  have h := full_frame hA hc hy (fun t h => hv t (ht h) : Valid T) hc'
  apply top_unique
  rw [← h, frame_le]
  exact fun _ hd => probe_mem (ht hd)

theorem contained (hA : Interior A) (hd : Patient d) {W : Submodule ℝ (J → ℝ)}
    (hw : c ∈ W) (h : ∀ v ∈ W, A v ∈ W) : probe A c d ∈ W := by
  have hg (v) (hv : v ∈ W) : gapMap A d v ∈ W := W.sub_mem hv (W.smul_mem _ (h v hv))
  let L := (gapMap A d).restrict hg
  have hi : Function.Injective L := by
    intro v w he
    exact Subtype.ext (gap_injective hA hd (congrArg Subtype.val he))
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hi ⟨c,hw⟩
  have he : gapMap A d v.val = c := congrArg Subtype.val hv
  rw [shadow_unique hA hd (probe_resolves hA c hd) (gap_eq.mp he)]
  exact v.property

theorem frame_forces_cyclic (hA : Interior A) (hv : Valid S) (hf : frame A c S = ⊤) :
    Cyclic A c := by
  intro W hw ha
  apply top_unique
  rw [← hf, frame_le]
  exact fun t ht => contained hA (hv t ht) hw ha

end Commons
