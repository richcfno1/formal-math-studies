import Frontier

/-! A nontrivial tied block yields another assignment with the same welfare.
The proof extracts a cycle in the original tight comparisons. -/
namespace Rent
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

theorem cycle_perm {S : Finset V} (hs : S.Nonempty) (R : V → V → Prop)
    (hf : ∀ i ∈ S, ∃ j ∈ S, i ≠ j ∧ R i j) :
    ∃ e : Equiv.Perm V, (∃ i, i ≠ e i) ∧ ∀ i, i = e i ∨ R i (e i) := by
  classical
  have ht (i : V) : ∃ j, i ∈ S → j ∈ S ∧ i ≠ j ∧ R i j := by
    by_cases hi : i ∈ S
    · obtain ⟨j,hj,ha,hb⟩ := hf i hi
      exact ⟨j,fun _ => ⟨hj,ha,hb⟩⟩
    · exact ⟨i,fun h => absurd h hi⟩
  choose f h using ht
  let U := S.powerset.filter (fun s => s.Nonempty ∧ s.image f ⊆ s)
  have hU : U.Nonempty := by
    refine ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hs,?_⟩⟩
    rintro _ h'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact (h i hi).1
  obtain ⟨s,hu,hmin⟩ := exists_min_image U card hU
  obtain ⟨hss,hs',hsub⟩ := mem_filter.mp hu
  have he : s.image f = s := by
    refine eq_of_subset_of_card_le hsub (hmin _ ?_)
    exact mem_filter.mpr ⟨mem_powerset.mpr (hsub.trans (mem_powerset.mp hss)),
      hs'.image _,image_mono f hsub⟩
  let g := fun i => if i ∈ s then f i else i
  have hg : Function.Surjective g := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨j,hj,hji⟩ := mem_image.mp (show i ∈ s.image f by rwa [he])
      exact ⟨j,by simp [g,hj,hji]⟩
    · exact ⟨i,by simp [g,hi]⟩
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg,rfl⟩)
  obtain ⟨a,ha⟩ := hs'
  refine ⟨e,⟨a,?_⟩,?_⟩
  · simpa [e,g,ha] using (h a (mem_powerset.mp hss ha)).2.1
  · intro i
    by_cases hi : i ∈ s
    · right
      simpa [e,g,hi] using (h i (mem_powerset.mp hss hi)).2.2
    · exact Or.inl (by simp [e,g,hi])

variable {W : V → V → ℤ}

theorem alternative (hz : ∀ i, W i i = 0) (hc : Closed (close W))
    (hb : ¬ Bounded (close W) 1) :
    ∃ e : Equiv.Perm V, (∃ i, i ≠ e i) ∧ ∑ i, W i (e i) = 0 := by
  classical
  unfold Bounded at hb
  push Not at hb
  obtain ⟨k,hk⟩ := hb
  let S := block (close W) k
  let p := fun i => close W i k
  have hp : Supports (close W) p := column hc k
  have hw := (close_iff _).mp hp
  have hfix (i : V) (hi : i ∈ S) : p i = - close W k i := by
    have hh := mem_block.mp hi
    unfold Tied at hh
    unfold p
    omega
  have hh (i : V) (hi : i ∈ S) : ∃ j ∈ S, i ≠ j ∧ p i - p j = W i j := by
    by_contra! hbad
    have hsl (j : V) (hne : i ≠ j) : p i - p j < W i j := by
      refine lt_of_le_of_ne (hw i j) (fun he => ?_)
      have hkj := hc.2 k i j
      have hle : close W i j ≤ W i j := close_le W i j
      have h0 := roundtrip hc k j
      have hpi := hfix i hi
      have hju : j ∈ S := by
        apply mem_block.mpr
        unfold Tied
        change close W i k - close W j k = W i j at he
        unfold p at hpi
        omega
      exact hbad j hju hne he
    let q := raiseByOne p {i}
    have hq : Supports W q := by
      intro a b
      by_cases ha : a = i
      · subst a
        by_cases hbi : b = i
        · subst b
          simp [hz]
        · have := hsl b (Ne.symm hbi)
          simp only [q,raiseByOne,mem_singleton,ite_true,ite_eq_right hbi]
          omega
      · have := hw a b
        simp only [q,raiseByOne,mem_singleton,ite_eq_right ha]
        split <;> omega
    have hi' : ∀ j ∈ S, q k - q j = p k - p j := fun j hj =>
      (tied_iff hc k j).mp (mem_block.mp hj) q p ((close_iff _).mpr hq) hp
    have hall (j : V) (hj : j ∈ S) : j = i := by
      have he := hi' i hi
      have he' := hi' j hj
      by_contra hne
      simp only [q,raiseByOne,mem_singleton,ite_true,ite_eq_right hne] at he he'
      omega
    exact hk.not_ge (card_le_one.mpr fun a ha b hb => (hall a ha).trans (hall b hb).symm)
  obtain ⟨e,he,hr⟩ := cycle_perm (show S.Nonempty from ⟨k,mem_self hc k⟩)
    (fun i j => p i - p j = W i j) hh
  refine ⟨e,he,?_⟩
  have hsum : ∑ i, W i (e i) = ∑ i, (p i - p (e i)) := by
    apply sum_congr rfl
    intro i _
    rcases hr i with h | h
    · rw [← h, hz, sub_self]
    · exact h.symm
  rw [hsum,sum_sub_distrib,Equiv.sum_comp,sub_self]

def Unique (W : V → V → ℤ) : Prop :=
  ∀ e : Equiv.Perm V, (∃ i, i ≠ e i) → 0 < ∑ i, W i (e i)

theorem unique_iff (hz : ∀ i, W i i = 0) (hn : ∀ i, 0 ≤ close W i i) :
    Unique W ↔ Bounded (close W) 1 := by
  have hc := close_valid hz hn
  constructor
  · intro h
    by_contra hb
    obtain ⟨e,he,heq⟩ := alternative hz hc hb
    exact (h e he).ne' heq
  · intro hb e he
    obtain ⟨a,ha⟩ := he
    have : Nonempty V := ⟨a⟩
    obtain ⟨p,hp⟩ := (grid_iff hz hn).mp (gaps_close.mpr (bounded_gaps hc hb))
    have hlt : ∑ i, (p i - p (e i)) < ∑ i, (Fintype.card V : ℤ) * W i (e i) := by
      refine sum_lt_sum ?_ ⟨a,mem_univ a,hp a _ ha⟩
      intro i _
      by_cases hi : i = e i
      · rw [← hi, sub_self, hz, mul_zero]
      · exact (hp i _ hi).le
    rw [sum_sub_distrib, Equiv.sum_comp, sub_self, ← mul_sum] at hlt
    exact pos_of_mul_pos_right hlt (Int.natCast_nonneg _)

def welfare (v : V → V → ℤ) (e : Equiv.Perm V) := ∑ i, v i (e i)

theorem welfare_iff (v : V → V → ℤ) :
    Unique (margin v 0) ↔
      ∀ e : Equiv.Perm V, (∃ i, i ≠ e i) → welfare v e < ∑ i, v i i := by
  have he (e : Equiv.Perm V) : ∑ i, margin v 0 i (e i) = (∑ i, v i i) - welfare v e := by
    rw [welfare,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i = e i
    · rw [← h]
      simp [margin]
    · simp [margin,h]
  simp only [Unique,he,sub_pos]

end Rent
