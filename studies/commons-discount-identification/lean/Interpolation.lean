import Ordering

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

variable {I : Type} [Fintype I] {δ η : I → ℝ} {X Q : I → J → ℝ} {g : J → ℝ}
variable {L : Finset I}

theorem irredundant (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hs : S.card ≤ Fintype.card J) (hd : d ∈ S) :
    probe A c d ∉ frame A c (S.erase d) := by
  rcases hs.eq_or_lt with he | h
  · exact essential hA hc hy hv he hd
  have hlin := proper_independent hA hc hy hv (frame_small h)
  have hn := hlin.notMem_span (⟨d,hd⟩ : S)
  intro hm
  apply hn
  apply (frame_le.mpr ?_) hm
  intro t ht
  obtain ⟨hne,ht'⟩ := mem_erase.mp ht
  exact Submodule.subset_span ⟨⟨t,ht'⟩,fun eq => hne (congrArg Subtype.val eq),rfl⟩


theorem cardinal_forms (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hs : S.card ≤ Fintype.card J) :
    ∃ F : S → ((J → ℝ) →ₗ[ℝ] ℝ), ∀ r t : S,
      F r (probe A c t.val) = if r = t then 1 else 0 := by
  choose F hf hz using fun r : S => separate (irredundant hA hc hy hv hs r.property)
  refine ⟨F,?_⟩
  intro r t
  split
  · rename_i he
    rw [← he]
    exact hf r
  · rename_i hn
    exact hz r _ (probe_mem (mem_erase.mpr ⟨fun h => hn (Subtype.ext h.symm),t.property⟩))

theorem free_actions (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hs : S.card ≤ Fintype.card J) (z : S → J → ℝ) :
    ∃ D : Tech J, ∀ d : S, D (probe A c d) = z d := by
  obtain ⟨F,hf⟩ := cardinal_forms hA hc hy hv hs
  refine ⟨∑ d, (F d).smulRight (z d), ?_⟩
  intro d
  rw [LinearMap.sum_apply]
  simp [hf,ite_smul]

theorem response_selectors (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hs : S.card ≤ Fintype.card J) :
    ∃ U : S → Tech J, ∀ r t : S,
      U r (probe A c t) = if r = t then A (probe A c t) else 0 := by
  choose U hu using fun r : S => free_actions hA hc hy hv hs
    (fun t => if r = t then A (probe A c t) else 0)
  exact ⟨U,hu⟩

end Commons
