import Tariffs

/-! An inclusion-minimal interval subcover has multiplicity at most two. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

def Covers (H : Finset ℕ) (F : Finset (Finset ℕ)) : Prop := H ⊆ F.biUnion id

def Irredundant (H : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  Covers H F ∧ ∀ I ∈ F, ¬ Covers H (F.erase I)

variable {F : Finset (Finset ℕ)}

theorem thin_cover (h : Covers H F) : ∃ G ⊆ F, Irredundant H G := by
  classical
  have ex : ∃ n, ∃ G ⊆ F, Covers H G ∧ G.card = n := ⟨_,F,Subset.rfl,h,rfl⟩
  obtain ⟨G,sub,hg,e⟩ := Nat.find_spec ex
  refine ⟨G,sub,hg,fun I hi he => ?_⟩
  have min := Nat.find_min' ex (show ∃ A ⊆ F, Covers H A ∧ A.card = (G.erase I).card from
    ⟨_,(erase_subset ..).trans sub, he,rfl⟩)
  have lt := card_erase_lt_of_mem hi
  omega

theorem two_at (h : Irredundant H F) (ints : ∀ I ∈ F, Block I) (t : ℕ) :
    (F.filter (fun I => t ∈ I)).card ≤ 2 := by
  let G := F.filter fun I => t ∈ I
  by_cases he : G.Nonempty
  · have nonempty : (G.biUnion id).Nonempty := by
      obtain ⟨I,hi⟩ := he
      exact ⟨t,mem_biUnion.mpr ⟨I,hi,(mem_filter.mp hi).2⟩⟩
    let l := (G.biUnion id).min' nonempty
    let r := (G.biUnion id).max' nonempty
    obtain ⟨I,ig,li⟩ := mem_biUnion.mp (show l ∈ G.biUnion id from min'_mem _ _)
    obtain ⟨L,lg,rl⟩ := mem_biUnion.mp (show r ∈ G.biUnion id from max'_mem _ _)
    obtain ⟨fi,ti⟩ := mem_filter.mp ig
    obtain ⟨fl,tl⟩ := mem_filter.mp lg
    have sub : G ⊆ {I,L} := by
      intro K kg
      by_contra ne
      simp at ne
      apply h.2 K (mem_filter.mp kg).1
      intro u hu
      obtain ⟨A,fa,ua⟩ := mem_biUnion.mp (h.1 hu)
      by_cases e : A = K
      · subst A
        have um : u ∈ G.biUnion id := mem_biUnion.mpr ⟨K,kg,ua⟩
        rcases le_total u t with a|a
        · exact mem_biUnion.mpr ⟨I,mem_erase.mpr ⟨Ne.symm ne.1,fi⟩,
            ints _ fi _ li _ ti _ (min'_le _ _ um) a⟩
        exact mem_biUnion.mpr ⟨L,mem_erase.mpr ⟨Ne.symm ne.2,fl⟩,
            ints _ fl _ tl _ rl _ a (le_max' _ _ um)⟩
      exact mem_biUnion.mpr ⟨A,mem_erase.mpr ⟨e,fa⟩,ua⟩
    exact (card_le_card sub).trans (by simpa using card_insert_le I ({L} : Finset (Finset ℕ)))
  simp [show F.filter (fun I => t ∈ I) = ∅ from not_nonempty_iff_eq_empty.mp he]

theorem double_count (F : Finset (Finset ℕ)) (Z : Finset ℕ) :
    ∑ I ∈ F, (I ∩ Z).card = ∑ t ∈ Z, (F.filter fun I => t ∈ I).card := by
  have eq : ∀ I : Finset ℕ, (I ∩ Z).card = ∑ t ∈ Z, if t ∈ I then 1 else 0 := by
    intro I
    simp [inter_comm]
  simp_rw [eq]
  rw [sum_comm]
  simp

theorem factor_two (h : Covers H F) (ints : ∀ I ∈ F, Block I) {Z : Finset ℕ}
    (enough : ∀ I ∈ F, (I ∩ H).card ≤ (I ∩ Z).card) : H.card ≤ 2 * Z.card := by
  obtain ⟨G,sub,hg⟩ := thin_cover h
  have le := sum_le_sum (s := G) (fun I hi => enough I (sub hi))
  rw [double_count,double_count] at le
  have left : ∑ _ ∈ H, (1 : ℕ) ≤ ∑ t ∈ H, (G.filter fun I => t ∈ I).card := by
    refine sum_le_sum fun t ht => ?_
    obtain ⟨I,ig,ti⟩ := mem_biUnion.mp (hg.1 ht)
    exact card_pos.mpr ⟨I,mem_filter.mpr ⟨ig,ti⟩⟩
  have right := sum_le_sum (s := Z) fun t _ => two_at hg (fun _ hi => ints _ (sub hi)) t
  simpa [Nat.mul_comm] using left.trans (le.trans right)

end Outage
