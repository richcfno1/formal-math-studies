import Separation

/-!
# Degree versus distance

All levels up to the distance of a given pair occur. A closed neighborhood
uses at most three levels, so the remaining vertices must cover the rest.
-/

open Finset
open scoped Classical
noncomputable section
namespace Shearer
variable {V : Type*} {G : SimpleGraph V}

theorem level_at (hc : G.Connected) (i j : V) (k : ℕ) (hk : k ≤ G.dist i j) :
    ∃ v, G.dist i v = k := by
  have h := hc i j
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  induction h with
  | refl =>
    refine ⟨i, ?_⟩
    symm
    simpa using hk
  | @tail x y _ hxy ih =>
    rcases le_or_gt k (G.dist i x) with h | h
    · exact ih h
    · exact ⟨y, by have := hxy.diff_dist_adj (u := i); omega⟩

variable [Fintype V]

theorem longest (hc : G.Connected) : ∃ i j, ∀ x y, G.dist x y ≤ G.dist i j := by
  have := hc.nonempty
  obtain ⟨⟨i, j⟩, _, h⟩ := univ.exists_max_image (fun p : V × V => G.dist p.1 p.2) univ_nonempty
  exact ⟨i, j, fun x y => h (x, y) (mem_univ _)⟩

theorem closed_corridor (hc : G.Connected) (i j u : V) :
    (univ.filter (fun v => G.Adj u v)).card + G.dist i j ≤ Fintype.card V + 1 := by
  let N := univ.filter (fun v => G.Adj u v)
  let W := univ \ insert u N
  let d := G.dist i u
  let L : Finset ℕ := {d, d+1, d-1}
  have hL : L.card ≤ 3 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    simp
  have hsub : range (G.dist i j + 1) ⊆ W.image (G.dist i) ∪ L := by
    intro k hk
    obtain ⟨v, rfl⟩ := level_at hc i j k (Nat.le_of_lt_succ (mem_range.mp hk))
    by_cases hv : v ∈ insert u N
    · apply mem_union_right
      simp only [L, d, mem_insert, mem_singleton]
      rcases mem_insert.mp hv with rfl | hv
      · exact Or.inl rfl
      · exact (mem_filter.mp hv).2.diff_dist_adj
    · exact mem_union_left _ (mem_image.mpr ⟨v, mem_sdiff.mpr ⟨mem_univ _, hv⟩, rfl⟩)
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le hL))
  rw [card_range] at hcard
  have hn : u ∉ N := fun h => G.loopless.irrefl _ (mem_filter.mp h).2
  have hsum := card_sdiff_add_card_eq_card (subset_univ (insert u N))
  rw [card_insert_of_notMem hn, card_univ] at hsum
  change N.card + _ ≤ _
  unfold W at hcard
  omega

end Shearer
