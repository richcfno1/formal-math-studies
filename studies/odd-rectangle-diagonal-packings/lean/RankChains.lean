import RankCount

open Finset
namespace OddGrids

noncomputable def rankOf (S : Finset Point) (test : Finset Point → Prop) : ℤ := by
  classical
  exact ↑((S.powerset.filter test).sup card)

theorem rank_choose (S : Finset Point) {test : Finset Point → Prop} (he : test ∅) :
    ∃ c ⊆ S, test c ∧ rankOf S test=(c.card:ℤ) := by
  classical
  have hn : (S.powerset.filter test).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),he⟩⟩
  obtain ⟨c,hc,hv⟩ := exists_mem_eq_sup _ hn card
  obtain ⟨hh,ht⟩ := mem_filter.mp hc
  exact ⟨c,mem_powerset.mp hh,ht,by unfold rankOf;rw [hv]⟩

theorem rank_ge {S c : Finset Point} {test : Finset Point → Prop}
    (hc : c ⊆ S) (ht : test c) : (c.card:ℤ) ≤ rankOf S test := by
  classical
  exact Nat.cast_le.mpr (le_sup (f:=card) (mem_filter.mpr ⟨mem_powerset.mpr hc,ht⟩))

noncomputable def incRank (R : Finset Point) (x y : ℤ) :=
  rankOf (R ∩ grid x y) Increasing

noncomputable def decRank (B : Finset Point) (h : ℤ) (a : Point) :=
  rankOf (B ∩ (Ico 0 a.1 ×ˢ Ico (a.2+1) h)) Decreasing

theorem inc_choose (R : Finset Point) (x y : ℤ) :
    ∃ c ⊆ R ∩ grid x y, Increasing c ∧ incRank R x y=(c.card:ℤ) :=
  rank_choose _ (by simp [Increasing])

theorem dec_choose (B : Finset Point) (h : ℤ) (a : Point) :
    ∃ c ⊆ B ∩ (Ico 0 a.1 ×ˢ Ico (a.2+1) h), Decreasing c ∧ decRank B h a=(c.card:ℤ) :=
  rank_choose _ (by simp [Decreasing])

variable {w h r s x y X Y : ℤ} {R B : Finset Point}

theorem inc_mono (R : Finset Point) (hx : x≤X) (hy : y≤Y) :
    incRank R x y ≤ incRank R X Y := by
  obtain ⟨c,hc,ht,he⟩ := inc_choose R x y
  rw [he]
  apply rank_ge _ ht
  intro a ha
  obtain ⟨ha',hp⟩ := mem_inter.mp (hc ha)
  exact mem_inter.mpr ⟨ha',box.mpr (by have := box.mp hp;omega)⟩

theorem inc_coords (R : Finset Point) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ incRank R x y ∧ incRank R x y ≤ x ∧ incRank R x y ≤ y := by
  obtain ⟨c,hc,ht,he⟩ := inc_choose R x y
  rw [he]
  have hg (a : Point) (ha : a ∈ c) := box.mp (mem_inter.mp (hc ha)).2
  refine ⟨by omega,?_,?_⟩
  · have hi : ∀ a ∈ c, ∀ b ∈ c, a.1=b.1 → a=b := by
      intro a ha b hb hh
      by_contra hn
      have := ht a ha b hb hn;omega
    simpa using rank_interval Prod.fst hx (fun a ha => (hg a ha).1) hi
  · have hi : ∀ a ∈ c, ∀ b ∈ c, a.2=b.2 → a=b := by
      intro a ha b hb hh
      by_contra hn
      have := ht a ha b hb hn;omega
    simpa using rank_interval Prod.snd hy (fun a ha => (hg a ha).2) hi

theorem inc_lipschitz (R : Finset Point) (hx : x≤X) (hy : y≤Y) :
    incRank R X Y ≤ incRank R x y + (X-x)+(Y-y) := by
  obtain ⟨c,hc,ht,he⟩ := inc_choose R X Y
  rw [he]
  let U := c.filter fun a => x≤a.1
  let V := c.filter fun a => y≤a.2
  let F := c ∩ grid x y
  have hg (a : Point) (ha : a ∈ c) := box.mp (mem_inter.mp (hc ha)).2
  have hU : (U.card:ℤ) ≤ X-x := by
    refine rank_interval Prod.fst hx ?_ ?_
    · intro a ha
      obtain ⟨ha',hl⟩ := mem_filter.mp ha
      exact ⟨hl,(hg a ha').1.2⟩
    · intro a ha b hb hh
      by_contra hn
      have := ht a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn;omega
  have hV : (V.card:ℤ) ≤ Y-y := by
    refine rank_interval Prod.snd hy ?_ ?_
    · intro a ha
      obtain ⟨ha',hl⟩ := mem_filter.mp ha
      exact ⟨hl,(hg a ha').2.2⟩
    · intro a ha b hb hh
      by_contra hn
      have := ht a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn;omega
  have hF : (F.card:ℤ) ≤ incRank R x y := by
    refine rank_ge ?_ (show Increasing F from ?_)
    · intro a ha
      obtain ⟨hca,hga⟩ := mem_inter.mp ha
      exact mem_inter.mpr ⟨(mem_inter.mp (hc hca)).1,hga⟩
    · exact fun a ha b hb => ht a (mem_inter.mp ha).1 b (mem_inter.mp hb).1
  have hall : c ⊆ F ∪ U ∪ V := by
    intro a ha
    have := hg a ha
    simp only [F,U,V,mem_union,mem_filter,mem_inter,box,ha,true_and]
    omega
  have := card_le_card hall
  have := card_union_le F U
  have := card_union_le (F ∪ U) V
  omega

theorem inc_grows {a : Point} (ha : a ∈ R) (hx : 0 ≤ a.1) (hy : 0 ≤ a.2) :
    incRank R a.1 a.2 < incRank R (a.1+1) (a.2+1) := by
  obtain ⟨c,hc,ht,he⟩ := inc_choose R a.1 a.2
  have hp (p : Point) (ph : p ∈ c) := box.mp (mem_inter.mp (hc ph)).2
  have hn : a ∉ c := by intro h;have := hp a h;omega
  have hsub : insert a c ⊆ R ∩ grid (a.1+1) (a.2+1) := by
    intro p ph
    rcases mem_insert.mp ph with h|h
    · subst p; exact mem_inter.mpr ⟨ha,box.mpr (by omega)⟩
    · exact mem_inter.mpr ⟨(mem_inter.mp (hc h)).1,box.mpr (by have := hp p h;omega)⟩
  have hinc : Increasing (insert a c) := by
    intro p ph q qh hne
    rcases mem_insert.mp ph with rfl|h
    · rcases mem_insert.mp qh with h'|h'
      · exact False.elim (hne h'.symm)
      exact Or.inr ⟨(hp q h').1.2,(hp q h').2.2⟩
    rcases mem_insert.mp qh with rfl|h'
    · exact Or.inl ⟨(hp p h).1.2,(hp p h).2.2⟩
    exact ht p h q h' hne
  have hl : ((insert a c).card:ℤ) ≤ incRank R (a.1+1) (a.2+1) := rank_ge hsub hinc
  rw [card_insert_of_notMem hn] at hl
  omega

end OddGrids
