import Ambiguity

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

def Rigid (A : Tech J) (c : J → ℝ) (S K : Finset ℝ) : Prop :=
  ∀ D, Parallel A c S D → Fixed A c K D → D = 0

theorem tech_ne (hA : Interior A) (hc : Positive c) : A ≠ 0 := by
  intro h
  exact positive_ne (acts_positive hA hc) (Classical.arbitrary J) (by rw [h]; rfl)

omit [Fintype J] [Nonempty J] in
theorem rank_one_ne {f : (J → ℝ) →ₗ[ℝ] ℝ} (hf : f ≠ 0) (hc : c ≠ 0) :
    f.smulRight c ≠ 0 := by
  intro h
  apply hf
  ext v
  have he : f v • c = 0 := DFunLike.congr_fun h v
  exact (smul_eq_zero.mp he).resolve_right hc

omit [Fintype J] in
theorem rigid_spans (hc : Positive c) (hk : K ⊆ S) (hr : Rigid A c S K) :
    frame A c S = ⊤ := by
  by_contra hn
  obtain ⟨f,hf,hz⟩ := (frame A c S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
  have h (d : ℝ) (hd : d ∈ S) : f.smulRight c (probe A c d) = 0 := by
    have e : f (probe A c d) = 0 := hz (probe_mem hd)
    simp [e]
  exact rank_one_ne hf (positive_ne hc (Classical.arbitrary J))
    (hr _ (fun t ht => ⟨0, by rw [h t ht, zero_smul]⟩) (fun t ht => h t (hk ht)))

theorem rigid_short (hA : Interior A) (hc : Positive c) (hv : Valid S) (hk : K ⊆ S)
    (hr : Rigid A c S K) (hs : S.card ≤ Fintype.card J) : K = S := by
  apply Subset.antisymm hk
  intro t ht
  by_contra hn
  have hsmall : (S.erase t).card < Fintype.card J := by
    rw [card_erase_of_mem ht]
    exact lt_of_lt_of_le (Nat.sub_lt (card_pos.mpr ⟨_,ht⟩) (by decide)) hs
  obtain ⟨f,hf,hz⟩ := (frame A c (S.erase t)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr (frame_small hsmall))
  let D := f.smulRight (A (probe A c t))
  have h (d : ℝ) (hd : d ∈ S) (hne : d ≠ t) : D (probe A c d) = 0 := by
    have e : f (probe A c d) = 0 := hz (probe_mem (mem_erase.mpr ⟨hne,hd⟩))
    simp [D,e]
  have he : Parallel A c S D := by
    intro d hd
    by_cases ht' : d = t
    · exact ⟨f (probe A c d), by rw [ht']; rfl⟩
    exact ⟨0,by rw [h d hd ht',zero_smul]⟩
  apply rank_one_ne hf (probe_ne hA hc (hv t ht))
  exact hr _ he (fun d hd => h d (hk hd) (fun eq => hn (eq ▸ hd)))

theorem rigid_anchor (hA : Interior A) (hc : Positive c) (hr : Rigid A c S K) :
    K.Nonempty := by
  by_contra hn
  exact tech_ne hA hc (hr A (fun t _ => ⟨1,by simp⟩) (fun t h => (hn ⟨t,h⟩).elim))

theorem rigid_singular (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hk : K ⊆ S) (hs : 1 < S.card) (hi : ¬ Function.Injective A)
    (hr : Rigid A c S K) : 1 < K.card := by
  by_contra! hle
  obtain ⟨t,ht⟩ := rigid_anchor hA hc hr
  obtain ⟨f,hf⟩ := normalized_exists hy hi
  let D := pencil A c f (-t) 1
  have e (s) (h : s ∈ S) : D (probe A c s) = (s-t) • A (probe A c s) := by
    unfold D
    rw [pencil_probe hA (hv s h) hf, one_mul, neg_add_eq_sub]
  have hD : D = 0 := hr _ (fun s h => ⟨s-t,e s h⟩)
    (fun s h => by rw [e s (hk h), card_le_one_iff.mp hle h ht, sub_self,zero_smul])
  apply hs.not_ge
  have hall (s) (h : s ∈ S) : s = t := by
    have he := e s h
    rw [hD,LinearMap.zero_apply] at he
    exact sub_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_right (probe_ne hA hc (hv _ h)))
  exact card_le_one_iff.mpr fun h g => (hall _ h).trans (hall _ g).symm

end Commons
