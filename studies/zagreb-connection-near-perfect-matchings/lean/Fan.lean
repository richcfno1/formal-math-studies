import Gap

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Zagreb
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable [DecidableEq V] [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

variable [Nontrivial V] {m r : ℕ} {A B : Finset V} {c : V}

theorem centre_of_max (hm : 4 ≤ m) (hr : r = 1 ∨ r = 2)
    (hn : Fintype.card V = 2 * m + r) (h : G.IsTree) (mat : hasMatching G m)
    (tight : ZC2 G = bound m r) : ∃ c : V, G.degree c = m + r := by
  obtain ⟨A,B,ht,ord⟩ := tree_cut h
  obtain ⟨_,hb,ha,_⟩ := (upper hm hr hn h mat ht ord).2 tight
  obtain ⟨c,hc⟩ := card_eq_one.mp ha
  have s := sum_excess h ht
  rw [← sum_core, hc, sum_singleton, excess] at s
  exact ⟨c,by omega⟩

theorem cut_from_centre (hn : Fintype.card V = 2 * m + r)
    (h : G.IsTree) (mat : hasMatching G m) (hc : G.degree c = m + r) :
    ∃ A B, cut G A B ∧ c ∈ A ∧ G.neighborFinset c = B ∧ #A = m ∧ #B = m+r := by
  obtain ⟨A,B,ht,_⟩ := tree_cut h
  have aux {S T : Finset V} (hs : cut G S T) (cs : c ∈ S) :
      G.neighborFinset c = T ∧ #S = m ∧ #T = m+r := by
    have ma := matching_left mat hs
    have card := cut_card hs
    have sub := isBipartiteWith_neighborFinset_subset hs.1 cs
    have mc := card_le_card sub
    rw [card_neighborFinset_eq_degree] at mc
    refine ⟨eq_of_subset_of_card_le sub ?_,by omega,by omega⟩
    rw [card_neighborFinset_eq_degree]
    omega
  have mem : c ∈ A ∪ B := by rw [ht.2]; exact mem_univ _
  rcases mem_union.mp mem with ma|mb
  · exact ⟨_,_,ht,ma,aux ht ma⟩
  · exact ⟨_,_,cut_swap ht,mb,aux (cut_swap ht) mb⟩

theorem left_leaves (h : G.IsTree) (ht : cut G A B) (ca : c ∈ A)
    (neigh : G.neighborFinset c = B) (x : V) (xa : x ∈ A) (nx : x ≠ c) :
    G.degree x = 1 := by
  have s := sum_excess h ht
  have sc := congrArg card neigh
  rw [card_neighborFinset_eq_degree] at sc
  rw [← sum_erase_add _ _ ca] at s
  have z : ∑ y ∈ A.erase c, excess G y = 0 := by unfold excess at *; omega
  have := sum_eq_zero_iff.mp z x (mem_erase.mpr ⟨nx, xa⟩)
  have pos := h.connected.preconnected.degree_pos_of_nontrivial x
  unfold excess at this
  omega

theorem right_twigs (hm : 4 ≤ m) (mat : hasMatching G m)
    (h : G.IsTree) (ht : cut G A B) (ca : c ∈ A)
    (neigh : G.neighborFinset c = B) (ha : #A = m) :
    #(core G B) = m - 1 ∧ ∀ w ∈ B, G.degree w ≤ 2 := by
  have tot := cut_card ht
  have aux : core G A ⊆ {c} := by
    intro x hx
    obtain ⟨xa,px⟩ := mem_filter.mp hx
    by_contra ne
    have dx := left_leaves h ht ca neigh x xa (mt mem_singleton.mpr ne)
    simp [excess,dx] at px
  have one := card_le_card aux
  rw [card_singleton] at one
  have lo := matching_core mat ht h (by omega)
  have hi := core_size G B
  have sb := sum_excess h (cut_swap ht)
  have cardB : #(core G B) = m - 1 := by omega
  refine ⟨cardB, fun w wb => ?_⟩
  by_cases pos : 0 < excess G w
  · have split := excess_split G B
    have z : ∑ x ∈ core G B, (excess G x - 1) = 0 := by omega
    have w0 := sum_eq_zero_iff.mp z w (mem_filter.mpr ⟨wb,pos⟩)
    unfold excess at w0
    omega
  · unfold excess at pos
    omega
end Zagreb
