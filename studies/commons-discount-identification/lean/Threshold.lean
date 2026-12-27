import Obstructions

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

def Enough (A : Tech J) (S K : Finset ℝ) : Prop :=
  Fintype.card J ≤ K.card ∨
    (Fintype.card J < S.card ∧ ((Function.Injective A ∧ K.Nonempty) ∨ 1 < K.card))

theorem rigid_iff (hA : Interior A) (hc : Positive c) (hv : Valid S) (hk : K ⊆ S) :
    Rigid A c S K ↔ Cyclic A c ∧ Enough A S K := by
  constructor
  · intro hr
    have hspan := rigid_spans hc hk hr
    have hy := frame_forces_cyclic hA hv hspan
    refine ⟨hy, ?_⟩
    obtain hs | hs := le_or_gt S.card (Fintype.card J)
    · left
      rw [rigid_short hA hc hv hk hr hs]
      exact not_lt.mp fun h => frame_small h hspan
    right
    refine ⟨hs, ?_⟩
    by_cases hi : Function.Injective A
    · exact Or.inl ⟨hi,rigid_anchor hA hc hr⟩
    exact Or.inr (rigid_singular hA hc hy hv hk
      (lt_of_le_of_lt (show 1 ≤ Fintype.card J from Fintype.card_pos) hs) hi hr)
  · rintro ⟨hy,h⟩ D hp hz
    rcases h with h | ⟨hs, ⟨hi, ⟨d,hd⟩⟩ | h⟩
    · exact controls (enough_probes hA hc hy (fun t ht => hv t (hk ht)) h) hz
    · exact one_zero hA hc hy hv hs hp hi (hk hd) (hz d hd)
    obtain ⟨t,ht,r,hr,hne⟩ := one_lt_card.mp h
    exact two_zeros hA hc hy hv hs hp (hk ht) (hk hr) hne.symm (hz t ht) (hz r hr)

theorem square_threshold (hA : Interior A) (hc : Positive c) (hv : Valid S)
    (hk : K ⊆ S) (hs : S.card = Fintype.card J) :
    Rigid A c S K ↔ Cyclic A c ∧ K = S := by
  refine ⟨fun h => ⟨((rigid_iff hA hc hv hk).mp h).1, rigid_short hA hc hv hk h hs.le⟩, ?_⟩
  rintro ⟨hy,rfl⟩
  exact (rigid_iff hA hc hv hk).mpr ⟨hy, Or.inl hs.ge⟩

theorem singular_many (hA : Interior A) (hc : Positive c) (hv : Valid S)
    (hk : K ⊆ S) (hs : Fintype.card J < S.card) (hi : ¬ Function.Injective A) :
    Rigid A c S K ↔ Cyclic A c ∧ 1 < K.card := by
  refine ⟨fun h => ?_, fun h => (rigid_iff hA hc hv hk).mpr
    ⟨h.1,Or.inr ⟨hs,Or.inr h.2⟩⟩⟩
  have hy := ((rigid_iff hA hc hv hk).mp h).1
  exact ⟨hy, rigid_singular hA hc hy hv hk
    (lt_of_le_of_lt (show 1 ≤ Fintype.card J from Fintype.card_pos) hs) hi h⟩

theorem nonsingular_many (hA : Interior A) (hc : Positive c) (hv : Valid S)
    (hk : K ⊆ S) (hs : Fintype.card J < S.card) (hi : Function.Injective A) :
    Rigid A c S K ↔ Cyclic A c ∧ K.Nonempty := by
  refine ⟨fun h => ⟨((rigid_iff hA hc hv hk).mp h).1, rigid_anchor hA hc h⟩, ?_⟩
  exact fun h => (rigid_iff hA hc hv hk).mpr ⟨h.1,Or.inr ⟨hs,Or.inl ⟨hi,h.2⟩⟩⟩

end Commons
