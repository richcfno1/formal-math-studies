import Spectrum

/-!
# The first possible missing join

Every vertex has a positive edge to each neighboring class. For binary
capacities, the two classes at any missing edge must therefore both
contain at least two vertices.
-/

namespace OddCut

open Finset
variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ} {d : ℝ}
    {a : V → I} {i : I} {x y : V}

theorem reaches_class (h : RingModel w A a d) (hd : 0 < low d)
    (hn : Near (a x) i) : ∃ z, a z = i ∧ 0 < A x z := by
  by_contra! he
  have choice : ∃ j, ∀ z, 0 < A x z → a z = j := by
    rcases hn with rfl | rfl
    · exact ⟨pv (a x), fun z hz =>
        (h.shape x z hz).resolve_left fun e => hz.not_ge (he z e)⟩
    · exact ⟨nx (a x), fun z hz =>
        (h.shape x z hz).resolve_right fun e => hz.not_ge (he z e)⟩
  obtain ⟨j,hj⟩ := choice
  have hm : avg w (A x) ≤ size w a j := by
    apply avg_mono h.prob
    intro z
    by_cases hz : 0 < A x z
    · rw [bit_true (show cell a j z from hj z hz)]
      exact h.kernel.cap _ _
    · exact (le_of_not_gt hz).trans (bit_nonneg _)
  have hh := (h.degree x).trans (hm.trans (mass_small h j))
  unfold high low at *
  linarith

theorem missing_seven (h : RingModel w A a d) (hd : 0 < low d)
    (hn : Near (a x) (a y)) (hz : A x y = 0) : 7 ≤ Fintype.card V := by
  classical
  have hne : a x ≠ a y := by
    intro e
    rw [e] at hn
    exact no_common _ _ _ hn hn hn
  have hxy : x ≠ y := fun e => hne (congrArg a e)
  obtain ⟨z,hz1,hz2⟩ := reaches_class h hd hn
  obtain ⟨u,hu1,hu2⟩ := reaches_class h hd ((near_rev _ _).mp hn)
  have hz' : z ≠ y := fun e => hz2.ne' (e.symm ▸ hz)
  have hu' : u ≠ x := fun e => hu2.ne' (by rw [e,h.kernel.symm,hz])
  let S := (univ.erase x).erase y
  have honto : S.image a = univ := by
    refine eq_univ_of_forall fun k => ?_
    obtain ⟨t,rfl⟩ := h.onto k
    rw [mem_image]
    by_cases hx : t = x
    · subst t
      refine ⟨u,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨hu',mem_univ _⟩⟩,hu1⟩
      exact fun e => hne (hu1.symm.trans (congrArg a e))
    by_cases hy : t = y
    · subst t
      refine ⟨z,mem_erase.mpr ⟨hz',mem_erase.mpr ⟨?_,mem_univ _⟩⟩,hz1⟩
      exact fun e => hne ((congrArg a e).symm.trans hz1)
    exact ⟨t,by simp [S,hx,hy],rfl⟩
  have hc : (S.image a).card ≤ S.card := card_image_le
  rw [honto,card_univ] at hc
  unfold S at hc
  rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ] at hc
  have : Fintype.card I = 5 := Fintype.card_fin _
  omega

theorem small_full (h : RingModel w A a d) (hd : 0 < low d) (hb : Binary A)
    (hn : Fintype.card V ≤ 6) : A = full a := by
  funext x y
  apply le_antisymm (bounded_by_full h _ _)
  by_cases he : Near (a x) (a y)
  · rw [full,bit_true he]
    rcases hb x y with e | e
    · have := missing_seven h hd he e
      omega
    · exact e.ge
  · rw [full,bit_false he]
    exact h.kernel.nonneg _ _

theorem at_least_five (h : Dense w A d) (ht : 3 < 8*d) : 5 ≤ Fintype.card V := by
  obtain ⟨a,ha⟩ := extend h ht
  simpa [I] using Fintype.card_le_of_surjective a ha.onto

end OddCut
