import Triples

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Zagreb
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable [DecidableEq V] [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

variable {A B : Finset V}

theorem cut_swap (ht : cut G A B) : cut G B A := ⟨ht.1.symm, (union_comm B A).trans ht.2⟩

theorem cut_disjoint (ht : cut G A B) : Disjoint A B := by
  exact disjoint_left.mpr fun _ a b => Set.disjoint_left.mp ht.1.disjoint a b

theorem cut_card (ht : cut G A B) : #A + #B = Fintype.card V := by
  rw [← card_union_of_disjoint (cut_disjoint ht), ht.2, card_univ]

theorem tree_cut [Nontrivial V] (h : G.IsTree) : ∃ A B, cut G A B ∧ #A ≤ #B := by
  obtain ⟨s,t,hst⟩ := isBipartite_iff_exists_isBipartiteWith.mp h.isBipartite
  have co : cut G s.toFinset t.toFinset := by
    refine ⟨by simpa using hst, ?_⟩
    have sub := isBipartiteWith_support_subset hst
    rw [h.connected.preconnected.support_eq_univ] at sub
    exact eq_univ_of_forall fun x => by simpa using sub (Set.mem_univ x)
  rcases le_total #s.toFinset #t.toFinset with h1|h1
  · exact ⟨_,_,co,h1⟩
  · exact ⟨_,_,cut_swap co,h1⟩

theorem sum_excess [Nontrivial V] (h : G.IsTree) (ht : cut G A B) :
    (∑ x ∈ A, excess G x) + 1 = #B := by
  have deg := isBipartiteWith_sum_degrees_eq_card_edges ht.1
  have add (x : V) (_ : x ∈ A) : G.degree x = excess G x + 1 := by
    have := h.connected.preconnected.degree_pos_of_nontrivial x
    unfold excess
    omega
  rw [sum_congr rfl add, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at deg
  have := cut_card ht
  have := h.card_edgeFinset
  omega

theorem no_leaf_pair (h : G.IsTree) (hn : 3 ≤ Fintype.card V) {x y : V}
    (e : G.Adj x y) : 0 < excess G x ∨ 0 < excess G y := by
  by_contra! hzero
  have dx := e.degree_pos_left
  have dy := e.degree_pos_right
  unfold excess at hzero
  have ux := degree_eq_one_iff_existsUnique_adj.mp (show G.degree x = 1 by omega)
  have uy := degree_eq_one_iff_existsUnique_adj.mp (show G.degree y = 1 by omega)
  have closed {a b : V} (hab : G.Adj a b) (ha : a = x ∨ a = y) : b = x ∨ b = y := by
    rcases ha with rfl|rfl
    · exact Or.inr (ux.unique hab e)
    · exact Or.inl (uy.unique hab e.symm)
  have aux {a b : V} (p : G.Walk a b) (ha : a = x ∨ a = y) : b = x ∨ b = y := by
    induction p with
    | nil => exact ha
    | cons e _ ih => exact ih (closed e ha)
  have sub : (univ : Finset V) ⊆ {x,y} := by
    intro z _
    obtain ⟨p⟩ := h.connected.preconnected x z
    simpa using aux p (Or.inl rfl)
  have hc := (card_le_card sub).trans (card_insert_le x {y})
  rw [card_univ, card_singleton] at hc
  omega

theorem hit_count {m : ℕ} (hm : hasMatching G m) (S : Finset V)
    (cover : ∀ x y, G.Adj x y → x ∈ S ∨ y ∈ S) : m ≤ #S := by
  obtain ⟨f,g,hf,hg,hfg,e⟩ := hm
  let k (i : Fin m) : V := if f i ∈ S then f i else g i
  have inj : Function.Injective k := by
    intro i j heq
    unfold k at heq
    split_ifs at heq
    · exact hf heq
    · exact (hfg _ _ heq).elim
    · exact (hfg _ _ heq.symm).elim
    · exact hg heq
  have sub : univ.image k ⊆ S := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    unfold k
    split_ifs with t
    · exact t
    · exact (cover _ _ (e i)).resolve_left t
  simpa [card_image_of_injective _ inj] using card_le_card sub

theorem matching_left {m : ℕ} (hm : hasMatching G m) (ht : cut G A B) : m ≤ #A := by
  apply hit_count hm
  intro x y e
  rcases ht.1.mem_of_adj e with a|b
  · exact Or.inl a.1
  · exact Or.inr b.2

theorem matching_core {m : ℕ} (hm : hasMatching G m) (ht : cut G A B)
    (h : G.IsTree) (hn : 3 ≤ Fintype.card V) : m ≤ #(core G A) + #(core G B) := by
  refine le_trans (hit_count hm (core G A ∪ core G B) ?_) (card_union_le _ _)
  intro x y e
  have all (z : V) (hz : 0 < excess G z) : z ∈ core G A ∪ core G B := by
    have hz' : z ∈ A ∪ B := by rw [ht.2]; exact mem_univ _
    simpa [core,hz] using hz'
  exact (no_leaf_pair h hn e).imp (all x) (all y)

end Zagreb
