import Cyclicity

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

def Parallel (A : Tech J) (c : J → ℝ) (S : Finset ℝ) (D : Tech J) : Prop :=
  ∀ t ∈ S, ∃ a : ℝ, D (probe A c t) = a • A (probe A c t)

def Fixed (A : Tech J) (c : J → ℝ) (K : Finset ℝ) (D : Tech J) : Prop :=
  ∀ t ∈ K, D (probe A c t) = 0

theorem essential (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hs : S.card = Fintype.card J) (hd : d ∈ S) :
    probe A c d ∉ frame A c (S.erase d) := by
  intro he
  have hl : frame A c S ≤ frame A c (S.erase d) := by
    apply frame_le.mpr
    intro t ht
    by_cases h : t = d
    · exact h.symm ▸ he
    exact probe_mem (mem_erase.mpr ⟨h,ht⟩)
  rw [full_frame hA hc hy hv hs] at hl
  apply frame_small _ (top_unique hl)
  rw [card_erase_of_mem hd, hs]
  exact Nat.sub_lt Fintype.card_pos (by decide)

/-- Rigidity of a map killing the extra probe and diagonal after postcomposition. -/
theorem extra_zero (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hs : S.card = Fintype.card J) (hd : Patient d) (hout : d ∉ S)
    (hz : D (probe A c d) = 0) (U : Tech J)
    (hU : ∀ t ∈ S, ∃ a : ℝ, U (D (probe A c t)) = a • probe A c t ∧
      (a = 0 → D (probe A c t) = 0)) : D = 0 := by
  apply controls (full_frame hA hc hy hv hs)
  intro t ht
  obtain ⟨a,ha,hz'⟩ := hU t ht
  apply hz'
  by_contra hn
  let R := S.erase t
  have hne : d ∉ R := fun h => hout (mem_of_mem_erase h)
  have hm : frame A c (insert d R) = ⊤ := by
    apply full_frame hA hc hy
    · intro r hr
      rcases mem_insert.mp hr with rfl | hr'
      · exact hd
      · exact hv _ (mem_of_mem_erase hr')
    · rw [card_insert_of_notMem hne, card_erase_of_mem ht,
        Nat.sub_add_cancel (card_pos.mpr ⟨_,ht⟩), hs]
  let L := U.comp D
  have hl : frame A c (insert d R) ≤ (frame A c R).comap L := by
    apply frame_le.mpr
    intro r hr
    change U (D (probe A c r)) ∈ frame A c R
    rcases mem_insert.mp hr with h | h
    · rw [h,hz,map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨b,hb,_⟩ := hU r (mem_of_mem_erase h)
      rw [hb]
      exact Submodule.smul_mem _ _ (probe_mem h)
  have hi : U (D (probe A c t)) ∈ frame A c R :=
    hl (show probe A c t ∈ frame A c (insert d R) by rw [hm]; trivial)
  rw [ha, Submodule.smul_mem_iff _ hn] at hi
  exact essential hA hc hy hv hs ht hi

theorem one_zero (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hs : Fintype.card J < S.card) (hp : Parallel A c S D)
    (hi : Function.Injective A) (hd : d ∈ S) (hz : D (probe A c d) = 0) :
    D = 0 := by
  have hle : Fintype.card J ≤ (S.erase d).card := by
    rw [card_erase_of_mem hd]; omega
  obtain ⟨T,_,ht,he⟩ := exists_subsuperset_card_eq (empty_subset _)
    (by simp : (∅ : Finset ℝ).card ≤ Fintype.card J) hle
  obtain ⟨U,hu⟩ := LinearMap.exists_leftInverse_of_injective A (LinearMap.ker_eq_bot.mpr hi)
  apply extra_zero hA hc hy (fun t h => hv t (mem_of_mem_erase (ht h))) he (hv d hd)
    (fun h => notMem_erase _ _ (ht h)) hz U
  intro t h
  obtain ⟨b,hb⟩ := hp t (mem_of_mem_erase (ht h))
  refine ⟨b,?_,fun e => by rw [hb,e,zero_smul]⟩
  rw [hb, map_smul, ← LinearMap.comp_apply, hu, LinearMap.id_apply]

theorem two_zeros (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hs : Fintype.card J < S.card) (hp : Parallel A c S D)
    {e : ℝ} (hd : d ∈ S) (he : e ∈ S) (hne : e ≠ d)
    (hz : D (probe A c d) = 0) (hw : D (probe A c e) = 0) : D = 0 := by
  have hle : Fintype.card J ≤ (S.erase d).card := by
    rw [card_erase_of_mem hd]; omega
  obtain ⟨T,hm,ht,hcard⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨hne,he⟩))
    (by rw [card_singleton]; exact Fintype.card_pos) hle
  have het := singleton_subset_iff.mp hm
  have hsmall : (T.erase e).card < Fintype.card J := by
    rw [card_erase_of_mem het,hcard]
    exact Nat.sub_lt Fintype.card_pos (by decide)
  have hvt : Valid T := fun t h => hv t (mem_of_mem_erase (ht h))
  obtain ⟨f,hfc,hf⟩ := separate (proper_excludes hA hy
    (fun t h => hvt t (mem_of_mem_erase h)) (frame_small hsmall))
  apply extra_zero hA hc hy hvt hcard (hv d hd) (fun h => notMem_erase _ _ (ht h))
    hz (dropAlong c f)
  intro t h
  by_cases hn : t = e
  · exact ⟨0,by simp [hn,hw],fun _ => by rw [hn,hw]⟩
  obtain ⟨b,hb⟩ := hp t (mem_of_mem_erase (ht h))
  refine ⟨b*t⁻¹,?_,?_⟩
  · rw [hb, map_smul, projected_action hA (hvt t h) hfc (hf _ (probe_mem (mem_erase.mpr ⟨hn,h⟩))),
      mul_smul]
  · intro h0
    rw [hb, (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (hvt t h).1.ne'), zero_smul]

end Commons
