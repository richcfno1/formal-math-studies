import RankChains

open Finset
namespace OddGrids

variable {w h r s : ℤ} {B : Finset Point} {a b : Point}

theorem dec_coords (B : Finset Point) (ha : a ∈ grid w h) :
    0 ≤ decRank B h a ∧ decRank B h a ≤ a.1 ∧ decRank B h a < h-a.2 := by
  have hb := box.mp ha
  obtain ⟨c,hc,ht,he⟩ := dec_choose B h a
  rw [he]
  have hg (p : Point) (hp : p ∈ c) :
      (0 ≤ p.1 ∧ p.1<a.1) ∧ a.2+1 ≤ p.2 ∧ p.2<h := by
    simpa using (mem_inter.mp (hc hp)).2
  refine ⟨by omega,?_,?_⟩
  · have hi : ∀ p ∈ c, ∀ q ∈ c, p.1=q.1 → p=q := by
      intro p hp q hq hh
      by_contra hn
      have := ht p hp q hq hn;omega
    simpa using rank_interval Prod.fst hb.1.1 (fun p hp => (hg p hp).1) hi
  · have hi : ∀ p ∈ c, ∀ q ∈ c, p.2=q.2 → p=q := by
      intro p hp q hq hh
      by_contra hn
      have := ht p hp q hq hn;omega
    have := rank_interval Prod.snd (show a.2+1 ≤ h by omega) (fun p hp => (hg p hp).2) hi
    omega

theorem dec_insert (ha : a ∈ B) (hg : a ∈ grid w h) :
    ∃ c ⊆ B, Decreasing c ∧ decRank B h a + 1=(c.card:ℤ) ∧
      ∀ p ∈ c, 0≤p.1 ∧ p.1≤a.1 ∧ a.2≤p.2 ∧ p.2<h := by
  obtain ⟨c,hc,ht,he⟩ := dec_choose B h a
  have hp (p : Point) (ph : p ∈ c) :
      (0 ≤ p.1 ∧ p.1<a.1) ∧ a.2+1 ≤ p.2 ∧ p.2<h := by
    simpa using (mem_inter.mp (hc ph)).2
  have hn : a ∉ c := by intro h;have := hp a h;omega
  refine ⟨insert a c,?_,?_,?_,?_⟩
  · intro p ph
    rcases mem_insert.mp ph with rfl|h
    · exact ha
    exact (mem_inter.mp (hc h)).1
  · intro p ph q qh hne
    rcases mem_insert.mp ph with rfl|h
    · rcases mem_insert.mp qh with h'|h'
      · exact False.elim (hne h'.symm)
      exact Or.inr ⟨(hp q h').1.2,(hp q h').2.1⟩
    rcases mem_insert.mp qh with rfl|h'
    · exact Or.inl ⟨(hp p h).1.2,(hp p h).2.1⟩
    exact ht p h q h' hne
  · rw [he,card_insert_of_notMem hn];omega
  · intro p ph
    rcases mem_insert.mp ph with h|h
    · subst p;have := box.mp hg;omega
    have := hp p h
    omega

theorem dec_cap (ha : a ∈ B) (hg : a ∈ grid w h)
    (hs : ∀ c ⊆ B, Decreasing c → (c.card:ℤ) ≤ s) : decRank B h a < s := by
  obtain ⟨c,hc,ht,he,_⟩ := dec_insert ha hg
  have := hs c hc ht
  omega

theorem dec_order (ha : a ∈ B) (hg : a ∈ grid w h) (hx : a.1 < b.1) (hy : b.2 < a.2) :
    decRank B h a < decRank B h b := by
  obtain ⟨c,hc,ht,he,hp⟩ := dec_insert ha hg
  have hl : (c.card:ℤ) ≤ decRank B h b := by
    apply rank_ge _ ht
    intro p ph
    refine mem_inter.mpr ⟨hc ph,?_⟩
    have := hp p ph
    simp only [mem_product,mem_Ico]
    omega
  omega

end OddGrids
