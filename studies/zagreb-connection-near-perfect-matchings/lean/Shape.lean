import Fan

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Zagreb
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable [DecidableEq V] [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

variable [Nontrivial V] {m r : ℕ} {c : V}

theorem figure_of_centre (hm : 4 ≤ m) (hn : Fintype.card V = 2 * m + r)
    (h : G.IsTree) (mat : hasMatching G m) (hc : G.degree c = m + r) :
    figure G m r := by
  obtain ⟨A,B,ht,ca,neigh,ha,hb⟩ := cut_from_centre hn h mat hc
  obtain ⟨cd,tw⟩ := right_twigs hm mat h ht ca neigh ha
  have sel (x : V) : x ∈ A ∨ x ∈ B := by
    rw [← mem_union,ht.2]; exact mem_univ _
  have eq : {x ∈ B | G.degree x = 2} = core G B := by
    ext x
    rw [mem_filter,core,mem_filter,excess]
    apply and_congr_right
    intro xb
    have := tw x xb
    constructor <;> intro H <;> omega
  have rest : {x ∈ B | ¬ G.degree x = 2} = {x ∈ B | G.degree x = 1} := by
    ext x
    simp only [mem_filter]
    apply and_congr_right
    intro xb
    have := tw x xb
    have := h.connected.preconnected.degree_pos_of_nontrivial x
    omega
  refine ⟨c,hc,?_,?_,by rw [neigh,eq,cd],?_⟩
  · intro x nx
    rcases sel x with xa|xb
    · rw [left_leaves h ht ca neigh x xa nx]; omega
    · exact tw x xb
  · intro x nx ne
    apply left_leaves h ht ca neigh x _ nx
    exact (sel x).resolve_right fun xb => ne ((G.mem_neighborFinset _ _).mp (neigh.symm ▸ xb))
  · have tot := card_filter_add_card_filter_not (s := B) (fun x => G.degree x = 2)
    rw [eq,cd,rest] at tot
    rw [neigh]
    omega

theorem max_of_centre (hm : 4 ≤ m) (hn : Fintype.card V = 2 * m + r)
    (h : G.IsTree) (mat : hasMatching G m) (hc : G.degree c = m + r) :
    ZC2 G = bound m r := by
  obtain ⟨A,B,ht,ca,neigh,ha,_⟩ := cut_from_centre hn h mat hc
  obtain ⟨_,tw⟩ := right_twigs hm mat h ht ca neigh ha
  rw [triple_sum h ht,sum_eq_single_of_mem c ca]
  · have step (w : V) (wb : w ∈ B) :
        excess G c * excess G w * walks3 G c w =
        excess G w * ((m + r - 1) * (m + r + 1)) := by
      have e := (G.mem_neighborFinset c w).mp (neigh.symm ▸ wb)
      rw [adjacent_walks h e]
      rcases eq_or_ne (excess G w) 0 with z|z
      · simp [z]
      · have := tw w wb
        unfold excess at *
        rw [show G.degree w - 1 = 1 by omega,hc,
          show 1 + (m + r - 1) + 1 = m + r + 1 by omega]
        ring
    have s := sum_excess h (cut_swap ht)
    rw [sum_congr rfl step, ← sum_mul, show (∑ w ∈ B, excess G w) = m - 1 by omega, bound]
    ring
  · intro x xa nx
    have z : excess G x = 0 := by simp [excess,left_leaves h ht ca neigh x xa nx]
    simp [z]

theorem two_orders {m r : ℕ} (hm : 4 ≤ m) (hr : r = 1 ∨ r = 2)
    (hn : Fintype.card V = 2 * m + r) (h : G.IsTree) (mat : hasMatching G m) :
    ZC2 G ≤ bound m r ∧ (ZC2 G = bound m r ↔ figure G m r) ∧
      (figure G m r ↔ ∃ c, G.degree c = m + r) := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨A,B,ht,ord⟩ := tree_cut h
  have fc : figure G m r ↔ ∃ c, G.degree c = m + r := by
    refine ⟨fun ⟨c,hc,_⟩ => ⟨c,hc⟩, fun ⟨_,hc⟩ => figure_of_centre hm hn h mat hc⟩
  refine ⟨(upper hm hr hn h mat ht ord).1,?_,fc⟩
  rw [fc]
  exact ⟨centre_of_max hm hr hn h mat, fun ⟨_,hc⟩ => max_of_centre hm hn h mat hc⟩

end Zagreb
